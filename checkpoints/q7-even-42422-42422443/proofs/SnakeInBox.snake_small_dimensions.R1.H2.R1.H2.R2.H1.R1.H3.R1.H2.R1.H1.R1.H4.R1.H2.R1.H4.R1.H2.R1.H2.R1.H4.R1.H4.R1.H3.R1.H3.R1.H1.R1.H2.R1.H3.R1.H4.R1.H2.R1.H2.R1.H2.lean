import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s29443 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151744991239) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 8486340042399976734772) (lf 3825541159) (lf 3825541159)) (node (lf 1761491) (lf 1022407285701640218) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 990879889018322966) (lf 2007219) (lf 2007219))) (node (node (lf 5033271307) (lf 1026938371845161046) (lf 5033271307) (lf 5033271307)) (node (lf 1369155862660448272) (lf 1135030259721961526) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15101272265) (lf 124806381404208) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 120957016965152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12147925139) (lf 117653515976732) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 9298194958719975735382) (lf 12416622761) (lf 12416622761)) (node (lf 15101272273) (lf 124809335472216) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 972891874627551292) (lf 3260709) (lf 3260709))) (node (node (lf 14966595739) (lf 837765192095285294) (lf 14966595739) (lf 14966595739)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 747675607630135310) (lf 893027) (lf 893027)) (lf 3375457))) (node (node (node (lf 1335435) (lf 139646903238684) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 9298140896832749518900) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269854691524) (lf 1022439171539320858) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566565) (lf 972859988790181910) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961448974183116652550) (lf 123154228772960) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 1144052852273938486) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868826) (lf 1130517868027969592) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 936838887815741476) (lf 3162371) (lf 3162371))) (node (node (lf 3825410071) (lf 1135009369000722460) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 9298185953719744233562) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134705812644037) (lf 7231790286609372577804) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424567) (lf 120960775290942) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777233) (lf 9297996778346138517550) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107521091) (lf 1022398488803180558) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 6789077440436839301140) (lf 7584194661) (lf 7584194661)) (lf 3359083))) (node (node (node (lf 188423) (lf 1026919680013271092) (lf 188423) (lf 188423)) (node (lf 11879669925) (lf 9372026952319524274228) (lf 11879669925) (lf 11879669925)) (node (lf 103367511432038939215151174) (lf 1130517866417356832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 990879889286758426) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 1135039056553410672) (lf 5436088337) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 8486511182484352008250) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101321431) (lf 127558583386172) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 999920074696146982) (lf 3260685) (lf 3260685))) (node (node (lf 14563942553) (lf 1026943867054456860) (lf 14563942553) (lf 14563942553)) (node (lf 5033730115) (lf 8855473106447699329120) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 8191075021639542636556) (lf 135805189808295) (lf 135805189808295)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 8486511175887282241582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845511) (lf 1022407285298987028) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 990879888884105236) (lf 16040911023) (lf 16040911023)) (lf 3408249))) (node (node (node (lf 1253511) (lf 981886982408585274) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1035945568885194806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 1022439172210409508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 990899680496353306) (lf 1040507) (lf 1040507))) (node (node (lf 5570256915) (lf 1080959575597105180) (lf 5570256915) (lf 5570256915)) (node (lf 34638441930775) (lf 9372026955618059157562) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690018337) (lf 1044959921273897028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 990910677089189936) (lf 3227927) (lf 3227927))) (node (node (lf 981886983751221386) (lf 1135039055815114780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736542807803314182) (lf 9372026978707803340900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738601) (lf 666610814337318926) (lf 66527500738601) (lf 66527500738601)) (lf 3342673)) (node (node (lf 56628540153895) (lf 9372026949020989390894) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712329) (lf 1130491477466808342) (lf 1712329) (lf 1712329)) (node (lf 16174948529) (lf 81368021696532) (lf 16174948529) (lf 16174948529)) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 125351036682247) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 9371783757939645825076) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 1130504671874973722) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 747680005542428694) (lf 2023603) (lf 2023603))) (node (node (lf 11476770955) (lf 117656804851798) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849705) (lf 125352379449398) (lf 132503030849705) (lf 132503030849705)) (node (lf 50033349713947) (lf 1022425978875985968) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783983) (lf 990900780410650656) (lf 17114783983) (lf 17114783983))) (node (node (lf 10256632912558071889926) (lf 126450682740764) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 9372026971011221946454) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 124809469722718) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 999917870841004092) (lf 3309863) (lf 3309863))) (node (node (lf 10403111055) (lf 1026916379263418414) (lf 10403111055) (lf 10403111055)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 1597603) (lf 963865983540641797) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 9298167918430513791028) (lf 3959808043) (lf 3959808043)) (node (lf 1098999269451923604) (lf 1022408385615937568) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072821) (lf 972859988790198294) (lf 2072821) (lf 2072821))) (node (node (lf 11745222795) (lf 1035953267681312868) (lf 11745222795) (lf 11745222795)) (node (lf 12148170915) (lf 8486466146488078221370) (lf 12148170915) (lf 12148170915)) (node (lf 16980353243) (lf 1044959920468590648) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 828753594928267302) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 1026938369496236060) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810909) (lf 9371981937213971415130) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867797004452) (lf 8559955859918876213260) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211577) (lf 127558113624126) (lf 3211577) (lf 3211577))) (node (node (lf 1297089471455658000) (lf 8486466139891008454702) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14832771213) (lf 1022418280012775438) (lf 14832771213) (lf 14832771213)) (node (lf 7584211047) (lf 990874391325884436) (lf 7584211047) (lf 7584211047)) (lf 3375473))) (node (node (node (lf 1237127) (lf 1144013270325116980) (lf 1237127) (lf 1237127)) (node (lf 11812552868) (lf 963872580610506806) (lf 11812552868) (lf 11812552868)) (node (lf 119311441748167) (lf 138003474546720) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 990883187821690906) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 138547391594616) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 9371954898024021098554) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114603743) (lf 138003205521470) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 891809487940714544) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 1135030259721961500) (lf 50029725442067) (lf 50029725442067)) (node (lf 1017928977795809475) (lf 1080987063925211232) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1908841) (lf 828739301277106188) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 10773348921001831055364) (lf 9371954891426951331886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130856783577286) (lf 124804502372372) (lf 130856783577286) (lf 130856783577286)) (node (lf 1974385) (lf 7674584206371291693076) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 1384581) (lf 1035930175722176517) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 1144031961552699446) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 124805710315558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 999920073890840602) (lf 2089211) (lf 2089211))) (node (node (lf 14161191059) (lf 98959670804508) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 981902374564741206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457315872) (lf 124809335324742) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195163) (lf 120958627577912) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1144052852273938460) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 1080990362460094566) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 675618013592076302) (lf 132506789404901) (lf 132506789404901)) (lf 3211609)) (node (node (lf 88859811084653856798556166) (lf 837768490630168628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206729) (lf 137998776107030) (lf 15101206729) (lf 15101206729)) (node (lf 958515) (lf 1044916484390223892) (lf 958515) (lf 958515)) (lf 125353386082309)))) (node (node (node (node (lf 286739) (lf 131950321729564) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 8855401024664405458996) (lf 11342766245) (lf 11342766245)) (node (lf 14698569875) (lf 137999044558874) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 792716001816215574) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1035947770123173978) (lf 1155085) (lf 1155085)) (node (lf 1450129) (lf 126451891093558) (lf 1450129) (lf 1450129)) (node (lf 12765696388194831515674) (lf 124809335144496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114833121) (lf 999920074293493792) (lf 17114833121) (lf 17114833121))) (node (node (lf 10256777044238822162438) (lf 139646432886812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665754) (lf 8412724223781565628506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859779) (lf 6124958620587021942796) (lf 1859779) (lf 1859779)) (node (lf 3178801) (lf 936856480001851454) (lf 3178801) (lf 3178801))) (node (node (lf 87971266216078) (lf 1144009971319881774) (lf 87971266216078) (lf 87971266216078)) (node (lf 15638012103) (lf 124803965501452) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 120955809005582) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 303109) (lf 1080959575597105159) (lf 303109) (lf 303109)) (node (lf 1400995) (lf 1026919679140855860) (lf 1400995) (lf 1400995)) (node (lf 48934106587207) (lf 124805307662368) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007221) (lf 8191246163922941165590) (lf 2007221) (lf 2007221))) (node (node (lf 1140973581) (lf 1144039658604183652) (lf 1140973581) (lf 1140973581)) (node (lf 837768498751226002) (lf 9371909862027747311674) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690034775) (lf 124807857881148) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 120957419618342) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 1144031961552699420) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 1135026961187274842) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 693631312455745548) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 999920078051590232) (lf 3359035) (lf 3359035))) (node (node (lf 1319057) (lf 9371909855430677545006) (lf 1319057) (lf 1319057)) (node (lf 14765654156) (lf 1022425976594284558) (lf 14765654156) (lf 14765654156)) (node (lf 7449927727) (lf 990876590349172756) (lf 7449927727) (lf 7449927727)) (lf 3482023))) (node (node (node (lf 204817) (lf 125351036895239) (lf 204817) (lf 204817)) (node (lf 11812503692) (lf 1035930175722176566) (lf 11812503692) (lf 11812503692)) (node (lf 135804250415303) (lf 1022408385884373028) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 990893083426488346) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14026940557) (lf 810743593928343580) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 9298185936127558189114) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827035) (lf 127558583386174) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 999895880608219184) (lf 3178773) (lf 3178773))) (node (node (lf 10404224881745549475850) (lf 125352379449372) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1459221259681832964) (lf 1144037459111116896) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 66528037642343) (lf 120955674787852) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 12148056227) (lf 9298185929530488422446) (lf 12148056227) (lf 12148056227)) (node (lf 130856783495310) (lf 1022431474555158548) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488242360368) (lf 6789194534027151147028) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3416479))) (node (node (node (lf 1646737) (lf 1080966174076698682) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866318) (lf 1080983764853276726) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 66526963769369) (lf 1022431475763118118) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711436586065756268) (lf 792721499374354464) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013756563) (lf 1008905279020367900) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 8855446079352376918102) (lf 1515577) (lf 1515577)) (node (lf 123710025179345) (lf 1022435876628267088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 999900278654746680) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477269) (lf 8043591159733843034158) (lf 33537319477269) (lf 33537319477269)) (node (lf 15503909063) (lf 1144040757646000230) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 693632412101591054) (lf 132506789388457) (lf 132506789388457)) (lf 3359067)) (node (node (lf 783718705347707014) (lf 1035926877187260468) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16174948497) (lf 1022431474689376278) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 999880487445446676) (lf 811091) (lf 811091)) (lf 98959536390149)))) (node (node (node (node (lf 1204357) (lf 9060679708) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 8265123228703135580212) (lf 11879653541) (lf 11879653541)) (node (lf 14832836757) (lf 1130517866014703642) (lf 14832836757) (lf 14832836757)) (node (lf 2007157) (lf 82467533324310) (lf 2007157) (lf 2007157))) (node (node (lf 1155211) (lf 1135026961925505114) (lf 1155211) (lf 1155211)) (node (lf 16174686353) (lf 1135039055815114806) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967399051474) (lf 124806918275128) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2072817) (lf 6789194542823244169252) (lf 2072817) (lf 2072817))) (node (node (lf 963853893275631750) (lf 1026922976333217820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 137451504287914) (lf 9298167939321234718810) (lf 137451504287914) (lf 137451504287914)) (node (lf 59930162274341) (lf 5903624713299868942348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 972891874627551294) (lf 3309873) (lf 3309873))) (node (node (lf 122056529330318) (lf 8412553062806469427246) (lf 122056529330318) (lf 122056529330318)) (node (lf 14564335817) (lf 1022435872064864268) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 990906276760911886) (lf 1958059) (lf 1958059)) (lf 3424615))) (node (node (node (lf 1351813) (lf 1135002772669693998) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 9298194940028278063156) (lf 12550791339) (lf 12550791339)) (node (lf 52232775720983) (lf 1130511269347491872) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 8560289131788860375062) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 1144040758250029158) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 981886981401952314) (lf 31339638464533) (lf 31339638464533)) (node (lf 1576329145255452758) (lf 138003205521468) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3326217) (lf 120957419634726) (lf 3326217) (lf 3326217))) (node (node (lf 10805780629) (lf 1080983764853276700) (lf 10805780629) (lf 10805780629)) (node (lf 1450145) (lf 8855464099248444571744) (lf 1450145) (lf 1450145)) (node (lf 131407277777095) (lf 720652910354235404) (lf 131407277777095) (lf 131407277777095)) (lf 3506491)) (node (node (lf 11476967587) (lf 8855419035764380090414) (lf 11476967587) (lf 11476967587)) (node (lf 16040730823) (lf 1044959917650018318) (lf 16040730823) (lf 16040730823)) (node (lf 1974511) (lf 720657308266528788) (lf 1974511) (lf 1974511)) (lf 3473779))) (node (node (node (lf 598041) (lf 138547391594550) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 1144016568389681206) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 1022424878559035428) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 972862187813453850) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1543675923) (lf 981880382318559260) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 9298194943326812946490) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17114587351) (lf 1022435875822960708) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 120958090723376) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 126451891093532) (lf 14698111123) (lf 14698111123)) (node (lf 1646789) (lf 9298194966416557129828) (lf 1646789) (lf 1646789)) (node (lf 66528037642341) (lf 999876089398935564) (lf 66528037642341) (lf 66528037642341)) (lf 3178833)) (node (node (lf 15369412773) (lf 9298194936729743179822) (lf 15369412773) (lf 15369412773)) (node (lf 1513271052884049936) (lf 1130525562193559572) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507191877809) (lf 7231952420594004721684) (lf 132507191877809) (lf 132507191877809)) (lf 3539325))) (node (node (node (lf 7379454317793767374980) (lf 1135009369739460666) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 1026943867054456886) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691900407449987383320) (lf 1022439172344627238) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14020088513050675347516) (lf 990893083829141536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83417800140907063963435012) (lf 98964099989532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 8486529212276024311894) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305049) (lf 1022439175163199568) (lf 15101305049) (lf 15101305049)) (node (lf 3326241) (lf 114354578505788) (lf 3326241) (lf 3326241))) (node (node (lf 10478020865789331144716) (lf 8855247898978539700270) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416071) (lf 9372081028500401651824) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 1144013269854765108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 1022439171270885398) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 999920073488187412) (lf 2023669) (lf 2023669)) (lf 102258473926663))))) (node (node (node (node (node (lf 548869) (lf 123154362794012) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 8855274923874838855732) (lf 7046766631) (lf 7046766631)) (node (lf 1794259) (lf 1022408385213284378) (lf 1794259) (lf 1794259)) (node (lf 2056439) (lf 8560009908611962896406) (lf 2056439) (lf 2056439))) (node (node (lf 1812062219) (lf 1035945570965700694) (lf 1812062219) (lf 1812062219)) (node (lf 1450159) (lf 1144037459110920246) (lf 1450159) (lf 1450159)) (node (lf 15101272217) (lf 96765278126128) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 999887084515196960) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147957909) (lf 119852807667740) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 9371981935014948159574) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 1022439175700070488) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 120960238354492) (lf 3309861) (lf 3309861))) (node (node (lf 10805764239) (lf 963865983540707374) (lf 10805764239) (lf 10805764239)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 990883187016384526) (lf 893003) (lf 893003)) (lf 3408225))) (node (node (node (lf 1597579) (lf 139647037456412) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 9371927873127721943092) (lf 15637881001) (lf 15637881001)) (node (lf 990910679371776148) (lf 1130525562596212762) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566517) (lf 120956345876502) (lf 8389566517) (lf 8389566517))) (node (node (lf 1215997189231337478) (lf 123154362990688) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3691405347) (lf 8043744288718243676218) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 1022435875017654328) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 120957285400612) (lf 3195139) (lf 3195139))) (node (node (lf 5972893719) (lf 1144016568389681180) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 8855473103149164445786) (lf 33539064504349) (lf 33539064504349)) (node (lf 134705812644005) (lf 7674512144379207122956) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473719) (lf 999917870841004094) (lf 3473719) (lf 3473719))) (node (node (lf 1297054836503805968) (lf 9371783754641110941742) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 6107521035) (lf 1022405085873045518) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 675621311992741908) (lf 8389533805) (lf 8389533805)) (lf 3391851))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 11879669901) (lf 1135006070466347060) (lf 11879669901) (lf 11879669901)) (node (lf 103367511432038939215151126) (lf 1022435873407041568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 8191075029336124031002) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 1144046255673950320) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 8855446063959214129210) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101321431) (lf 124807723647038) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 828759092486406192) (lf 3293453) (lf 3293453))) (node (node (lf 14564139161) (lf 1035951066443415580) (lf 14564139161) (lf 14564139161)) (node (lf 5570601027) (lf 1035951067651424352) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 747674508118507532) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195205)) (node (node (lf 1351717) (lf 8855446057362144362542) (lf 1351717) (lf 1351717)) (node (lf 14966907023) (lf 1022408384810631188) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 8191075026037589147668) (lf 2089199) (lf 2089199)) (lf 3424633))) (node (node (node (lf 1384583) (lf 1008908580172857402) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122137102) (lf 1080981565829988406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798002144061571222) (lf 1044959919126413348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 990900780007997466) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 95665565057052) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1135009369001230394) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332689952801) (lf 1022431477910601798) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 999920075367235632) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1144046255204073500) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 1135032458745413732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 990873291411587086) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 30239724199971) (lf 1135002771931463726) (lf 30239724199971) (lf 30239724199971)) (node (lf 1843409) (lf 1022408384944848918) (lf 1843409) (lf 1843409)) (node (lf 1085498367650955440) (lf 936830091722719252) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 125353386082332) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 8043744285419708792884) (lf 3825606697) (lf 3825606697)) (node (lf 14430134467) (lf 124804905009178) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 7305658333195195957270) (lf 2056419) (lf 2056419))) (node (node (lf 10403045515) (lf 1135024762902249558) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 1135032458745249846) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844703002698) (lf 1022431476434206768) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783967) (lf 8560181050895361425440) (lf 17114783967) (lf 17114783967))) (node (node (lf 10256777027746147745798) (lf 131948911968284) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064487963) (lf 1135024762164019286) (lf 33539064487963) (lf 33539064487963)) (node (lf 843875) (lf 138003609256030) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 1044953867785797692) (lf 3408175) (lf 3408175))) (node (node (lf 14966546583) (lf 1035923578652377134) (lf 14966546583) (lf 14966546583)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 990888684574605326) (lf 909355) (lf 909355)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 963865983540641799) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 9371954894725486215220) (lf 3959775267) (lf 3959775267)) (node (lf 1098999269854576788) (lf 1022413883174158368) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549813) (lf 120956345892886) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171595) (lf 1080989263820882020) (lf 1171595) (lf 1171595)) (node (lf 12148170899) (lf 8855401027962940342330) (lf 12148170899) (lf 12148170899)) (node (lf 1843421) (lf 15234220092) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 7674674288259443916838) (lf 3547567) (lf 3547567))) (node (node (lf 3825475609) (lf 1035945568885194780) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 1080983765390327898) (lf 34638576148527) (lf 34638576148527)) (node (lf 1044961022799544484) (lf 675616913946230796) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227961) (lf 999920076843630662) (lf 3227961) (lf 3227961))) (node (node (lf 1297089471455625232) (lf 8855401021365870575662) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14832672909) (lf 124804099702798) (lf 14832672909) (lf 14832672909)) (node (lf 8523751535) (lf 5903651739295679725588) (lf 8523751535) (lf 8523751535)) (lf 3408241))) (node (node (node (lf 1368199) (lf 102258474139653) (lf 1368199) (lf 1368199)) (node (lf 96768433094796) (lf 981886979388424246) (lf 96768433094796) (lf 96768433094796)) (node (lf 122610110881991) (lf 1022439171941974048) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 792718200839471130) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 139646903238776) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 8486529196882861523002) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070935) (lf 15235514430) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 936845484885508144) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1144037459110920220) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 990893082486964236) (lf 62129454243941) (lf 62129454243941)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 8486529190285791756334) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122059750949006) (lf 137998641905684) (lf 122059750949006) (lf 122059750949006)) (node (lf 62129454063665) (lf 747678906030800916) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 1646725) (lf 1035930177802911802) (lf 1646725) (lf 1646725)) (node (lf 792729753094504590) (lf 1008926169741606966) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1777753) (lf 124805710331942) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1044956070164627482) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 837768490630152220) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 9298140915524447191126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457250336) (lf 1022439174492110918) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277083) (lf 1044936275599523896) (lf 3277083) (lf 3277083))) (node (node (lf 33537051025429) (lf 810743594062610478) (lf 33537051025429) (lf 33537051025429)) (node (lf 14430036163) (lf 9298240003512342544486) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404873) (lf 8191029986742780477454) (lf 132506789404873) (lf 132506789404873)) (lf 3227993)) (node (node (lf 88859811120682653817520134) (lf 963869282075590708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948553) (lf 137998776123414) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 936830091722735636) (lf 974947) (lf 974947)) (lf 126452897726469)))) (node (node (node (node (lf 548899) (lf 131948911755271) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 963869284357554228) (lf 11879653543) (lf 11879653543)) (node (lf 14832836819) (lf 1022424877887946778) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 8191147084731138834454) (lf 1859763) (lf 1859763))) (node (node (lf 9887580933094851559428) (lf 1080983766396960858) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974449) (lf 1135033558256894006) (lf 1974449) (lf 1974449)) (node (lf 122610379350227) (lf 1022439173015715888) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089213) (lf 1044956070567280672) (lf 2089213) (lf 2089213))) (node (node (lf 10268893331) (lf 963872580610506780) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 8486511200076538052698) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859747) (lf 639588117061419020) (lf 1859747) (lf 1859747)) (node (lf 3211569) (lf 972885277557686334) (lf 3211569) (lf 3211569))) (node (node (lf 999887088542466190) (lf 7896044228741662457902) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 936826793187852302) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381))) (node (node (node (lf 565253) (lf 1135002771930857477) (lf 565253) (lf 565253)) (node (lf 1532075) (lf 9371972909123995729972) (lf 1532075) (lf 1532075)) (node (lf 48934106587159) (lf 137999447195680) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 8191291199919214952470) (lf 2023543) (lf 2023543))) (node (node (lf 2214731791) (lf 1080990363332509798) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 8265123232001670463546) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 124808529051708) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 999890383050080294) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 1008926169741606940) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 1144034160576233562) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 990876589812301836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 8560289168072744091736) (lf 3391803) (lf 3391803))) (node (node (lf 1843361) (lf 8265123225404600696878) (lf 1843361) (lf 1843361)) (node (lf 14765555852) (lf 1022431474152505358) (lf 14765555852) (lf 14765555852)) (node (lf 8523735087) (lf 6051252713483388846100) (lf 8523735087) (lf 8523735087)) (lf 3359091))) (node (node (node (lf 335889) (lf 131950321729590) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1080966172666970166) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 936833390257602586) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14027071633) (lf 95661135872028) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319124) (lf 9371972912422530613306) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 17114587355) (lf 1022425980218163268) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 1044931877553012784) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426366930962) (lf 1135032458745249820) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1614019) (lf 9372081019704308629600) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 999876089398919180) (lf 62129454243913) (lf 62129454243913)) (lf 3260743)) (node (node (lf 15369281699) (lf 9371972905825460846638) (lf 15369281699) (lf 15369281699)) (node (lf 1712209) (lf 1130517865612050452) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 792714902304587796) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441021))) (node (node (node (lf 1384601) (lf 1080966174210916410) (lf 1384601) (lf 1384601)) (node (lf 1071953480082833550) (lf 119854821228598) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12691792317210438467608) (lf 1130517866820010022) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347516) (lf 7674638256163890004000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 1026919677798285340) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 1008923972329013334) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321433) (lf 1130522267685158992) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 990906279579484216) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477261) (lf 8264952088618760306734) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466154191170060422) (lf 9372081023002843512934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 990876589946519566) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835)) (node (node (lf 8486285992611741450374) (lf 1080962874132054068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948553) (lf 1130517865746268182) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 8191291198819703324692) (lf 811059) (lf 811059)) (lf 98959536390151)))) (node (node (node (node (lf 1138823) (lf 138546786828293) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 8486484157588052852788) (lf 12416524453) (lf 12416524453)) (node (lf 16443449541) (lf 1022435873004388378) (lf 16443449541) (lf 16443449541)) (node (lf 8389599349) (lf 882787994900594710) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187981) (lf 1144034161046044762) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 1144046255204073526) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 138001057808440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072801) (lf 792723698397610020) (lf 2072801) (lf 2072801))) (node (node (lf 1253401) (lf 1035930175722176540) (lf 1253401) (lf 1253401)) (node (lf 137451504287898) (lf 9371954915616207143002) (lf 137451504287898) (lf 137451504287898)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326257) (lf 120960238354494) (lf 3326257) (lf 3326257))) (node (node (lf 122056126677134) (lf 8486340039101441851438) (lf 122056126677134) (lf 122056126677134)) (node (lf 15638077641) (lf 124809334849548) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 990910674807488526) (lf 1859755) (lf 1859755)) (lf 3457383))) (node (node (node (lf 1613957) (lf 1144009971790233646) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 9371981916323250487348) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 720660606801412122) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 131950321795184) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 9298140900131284402234) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025195735) (lf 15235514428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 999890383050096678) (lf 3178765) (lf 3178765))) (node (node (lf 12416393365) (lf 119854821228572) (lf 12416393365) (lf 12416393365)) (node (lf 12349472928) (lf 1026943868396666976) (lf 12349472928) (lf 12349472928)) (node (lf 135805324288199) (lf 7674566187574735667212) (lf 135805324288199) (lf 135805324288199)) (lf 3522875)) (node (node (lf 12013838499) (lf 981880384332185646) (lf 12013838499) (lf 12013838499)) (node (lf 14027382927) (lf 1022401787740766228) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 720657308400746516) (lf 16175194287) (lf 16175194287)) (lf 3539315))) (node (node (node (lf 598057) (lf 138547525812278) (lf 598057) (lf 598057)) (node (lf 25841409253391) (lf 981902372551442486) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804653068439) (lf 1022425978070679588) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543862660726840) (lf 120956614328346) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1812111379) (lf 1008901980485435420) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 9371981919621785370682) (lf 31339772796967) (lf 31339772796967)) (node (lf 2089183) (lf 124809335308356) (lf 2089183) (lf 2089183)) (node (lf 3326229) (lf 999895880608235568) (lf 3326229) (lf 3326229))) (node (node (lf 12550627467) (lf 1135033558256893980) (lf 12550627467) (lf 12550627467)) (node (lf 1876165) (lf 9371981942711529554020) (lf 1876165) (lf 1876165)) (node (lf 62129454227529) (lf 990910674673270796) (lf 62129454227529) (lf 62129454227529)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 9371981913024715604014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513271053890756624) (lf 1044959918052671508) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175145169) (lf 7674674278363839266836) (lf 16175145169) (lf 16175145169)) (lf 3359103))) (node (node (node (lf 1138699) (lf 1144016568860000314) (lf 1138699) (lf 1138699)) (node (lf 1369121227842846736) (lf 1035951066443415606) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272279) (lf 1044959919260631078) (lf 15101272279) (lf 15101272279)) (node (lf 139105000128732) (lf 87965091463200) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10182728842672787832836) (lf 1135006070465789980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511025036863824265240) (lf 8855464093750886432854) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890961569) (lf 1130525566220091472) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 118753161887804) (lf 3178789) (lf 3178789))) (node (node (lf 10478020867438799912972) (lf 810743598491795502) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5973286983) (lf 1144052852273938552) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110232232) (lf 990879888481452046) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539291)) (node (node (lf 1384489) (lf 7896044232040197341236) (lf 1384489) (lf 1384489)) (node (lf 5839151123) (lf 1130525562327777302) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 990876590483390486) (lf 2056437) (lf 2056437)) (lf 102263641554972))))) (node (node (node (node (node (lf 90119) (lf 125351036682245) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 837768494790950964) (lf 3288670245) (lf 3288670245)) (node (lf 1728707) (lf 1022413882771505178) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 6789140491931134230550) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 1035945571099918422) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 1035953265466703926) (lf 16174686383) (lf 16174686383)) (node (lf 1008925627905540248) (lf 138000520937520) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 120957016981536) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 810731505810817156) (lf 123151745204252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1080981566367072342) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272225) (lf 1130525566756962392) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 999913472794427452) (lf 3162407) (lf 3162407))) (node (node (lf 14966595735) (lf 981880382318624814) (lf 14966595735) (lf 14966595735)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 792711603769704462) (lf 892971) (lf 892971)) (lf 3440993))) (node (node (node (lf 1335443) (lf 837765192095219717) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 8855446060660679245876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1098999269854691476) (lf 1044959918455324698) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852564533) (lf 1044917583901851670) (lf 7852564533) (lf 7852564533))) (node (node (lf 1215997189164187654) (lf 1144037459715145824) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3691405331) (lf 8265105217603160948794) (lf 3691405331) (lf 3691405331)) (node (lf 15101305051) (lf 124809335210040) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 792724797909237798) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 981902372551442460) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 1035947769116541018) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 990873291277369356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 1044953867785797694) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164750401552) (lf 8043744282121173909550) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14832771269) (lf 1022408384407977998) (lf 14832771269) (lf 14832771269)) (node (lf 8389501029) (lf 7231799298206673846292) (lf 8389501029) (lf 8389501029)) (lf 3457387))) (node (node (node (lf 581639) (lf 98964972961844) (lf 581639) (lf 581639)) (node (lf 11476967565) (lf 1144013269855305780) (lf 11476967565) (lf 11476967565)) (node (lf 103367511432038939215052822) (lf 1130522264463933472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 6494001596149522546714) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956877) (lf 1144046255204073479) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 1008908579166224442) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114603743) (lf 124808529051710) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 96761184485424) (lf 3162383) (lf 3162383))) (node (node (lf 7969822190145161576596) (lf 1080987063388209180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 9298194964217533874272) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 792710504258076684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227973)) (node (node (lf 55528894308389) (lf 1008901982096457774) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040648847) (lf 1022418280415428628) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 1646727) (lf 1026922978548154426) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 117655797940278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076770979996205891734) (lf 1022413883576811558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 990906277566218266) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 1135002771930857500) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1144016568390189114) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287299617) (lf 1130517868967493702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 101159230996536) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 138546787581980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504451858438) (lf 1144039658134372452) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642281) (lf 6789077437138304417806) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 56628540203047) (lf 1144009971320422446) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974481) (lf 1022413882503069718) (lf 1974481) (lf 1974481)) (node (lf 974965) (lf 120956211658772) (lf 974965) (lf 974965)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 126450682527751) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 8265105214304626065460) (lf 7046832169) (lf 7046832169)) (node (lf 14430134419) (lf 137999044542490) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 7674593214670058078230) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 1026940570734198874) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 1144039658134208566) (lf 16174686383) (lf 16174686383)) (node (lf 12765696389844703002650) (lf 1130517867491098672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114718431) (lf 990906277968871456) (lf 17114718431) (lf 17114718431))) (node (node (lf 84023517546404981246148614) (lf 8053506076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 1144031961552978006) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876195) (lf 127558584336488) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 122060555403324) (lf 3457327) (lf 3457327))) (node (node (lf 14966546575) (lf 95665565122606) (lf 14966546575) (lf 14966546575)) (node (lf 14027399367) (lf 1022418279878557708) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 828740400922951694) (lf 811083) (lf 811083)) (lf 3375461))) (node (node (node (lf 106501) (lf 981880385338818606) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 8486529193584326639668) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 1130500274231050272) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 999881586957074454) (lf 2007269) (lf 2007269))) (node (node (lf 1433743) (lf 125353252028516) (lf 1433743) (lf 1433743)) (node (lf 12550824099) (lf 963872582892437562) (lf 12550824099) (lf 12550824099)) (node (lf 2072797) (lf 16844832828) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 91263626346534) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 117655797940252) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 9298239996915272777818) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 990874390789013516) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277113) (lf 990910679236673616) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164750401552) (lf 963865985822670894) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14765654212) (lf 124804099719182) (lf 14765654212) (lf 14765654212)) (node (lf 7584210991) (lf 693635710502256660) (lf 7584210991) (lf 7584210991)) (lf 3441009))) (node (node (node (lf 1630343) (lf 117653515976709) (lf 1630343) (lf 1630343)) (node (lf 11812552844) (lf 1008908577555300406) (lf 11812552844) (lf 11812552844)) (node (lf 135804653084887) (lf 1130525562998865952) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 792718200973688858) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1144052852743716988) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 8855464078357723643962) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070935) (lf 16846127166) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 972874282441343024) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1035953265466703900) (lf 50031738707987) (lf 50031738707987)) (node (lf 1459205866317692932) (lf 9372026976508780085344) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500755045) (lf 76969975185420) (lf 66527500755045) (lf 66527500755045)) (lf 3162439)) (node (node (lf 10773348927599102173188) (lf 8855464071760653877294) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 130855843971214) (lf 1022424877485293588) (lf 130855843971214) (lf 130855843971214)) (node (lf 13577312605488510992464) (lf 747678906165018644) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375485))) (node (node (node (lf 1253521) (lf 1035930175722176519) (lf 1253521) (lf 1253521)) (node (lf 1071953480082866342) (lf 1026940568519524406) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769431) (lf 1022424878693253158) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 6789140497428692369440) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 963869282075574300) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 9371927891819419615318) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401054597152) (lf 1130525565549002822) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 936849882932035640) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 6862999539014284247086) (lf 33537051025421) (lf 33537051025421)) (node (lf 15503777987) (lf 9372026979807314968678) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404841) (lf 6125012664882062114830) (lf 132506789404841) (lf 132506789404841)) (lf 3277145)) (node (node (lf 96218610196643) (lf 981883680853508148) (lf 96218610196643) (lf 96218610196643)) (node (lf 16175079633) (lf 1022424877619511318) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 972858889278570516) (lf 974931) (lf 974931)) (lf 95666437472284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 9298122882434240004148) (lf 12416524455) (lf 12416524455)) (node (lf 14832836805) (lf 1022425977399590938) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 828744798835245078) (lf 1728691) (lf 1728691))) (node (node (lf 1206973497100812292) (lf 1135026961187028997) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686353) (lf 1144040757645852726) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350171) (lf 1130525564072607792) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089201) (lf 8560289137286418513952) (lf 2089201) (lf 2089201))) (node (node (lf 14429659287) (lf 981886979388424220) (lf 14429659287) (lf 14429659287)) (node (lf 94905178115550791936065562) (lf 8855446081551400173658) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 990869992742436876) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 999906875724562494) (lf 3244337) (lf 3244337))) (node (node (lf 122056529363094) (lf 8043618181331607306286) (lf 122056529363094) (lf 122056529363094)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 972855590743687182) (lf 1958115) (lf 1958115)) (lf 3359079))) (node (node (node (lf 1155205) (lf 1135002772535476270) (lf 1155205) (lf 1155205)) (node (lf 1400971) (lf 8855473082258443518004) (lf 1400971) (lf 1400971)) (node (lf 52232775721031) (lf 124805307678752) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 8191327228716233981974) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473615) (lf 1080990363466727526) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 8486484160886587736122) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825498701911) (lf 138002668585020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 936839987327385638) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 1026940568519524380) (lf 12416393367) (lf 12416393367)) (node (lf 1515697) (lf 9372081016405773746266) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 6493974566855176880140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 1044957174105440350) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 8412697177994545545262) (lf 2617548835) (lf 2617548835)) (node (lf 120960239304844) (lf 1022435872199081998) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194343) (lf 6493974571253223391252) (lf 16175194343) (lf 16175194343)) (lf 3391859))) (node (node (node (lf 598033) (lf 131948911968263) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 102262634922038) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415255) (lf 124805576097828) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 120956614311962) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027202705) (lf 837765192095219740) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 8855473085556978401338) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587351) (lf 1022431477776384068) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 936845484885524528) (lf 3227925) (lf 3227925))) (node (node (lf 10404369013426366930954) (lf 1144039658134208540) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15369543875) (lf 8855473108646722584676) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 1044912086343712780) (lf 62129454243881) (lf 62129454243881)) (lf 3293511)) (node (node (lf 12148088997) (lf 8855473078959908634670) (lf 12148088997) (lf 12148088997)) (node (lf 1513271053890756680) (lf 1022435872601735188) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194345) (lf 990888684977258516) (lf 16175194345) (lf 16175194345)) (lf 3473789))) (node (node (node (lf 1646745) (lf 102263507845178) (lf 1646745) (lf 1646745)) (node (lf 1071952929991475342) (lf 1135026961187029046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691900403601495359512) (lf 1022435873809694758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756220) (lf 990888685782564896) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7748434236364146507923) (lf 1035926877187244060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 9298167937122211463254) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025179297) (lf 124809335406672) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 990910677626060856) (lf 3244321) (lf 3244321))) (node (node (lf 33537050976269) (lf 8412526041208705155118) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 1135039055815180400) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461608) (lf 6125039686479826386958) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440987)) (node (node (lf 1035920284480454790) (lf 98964100005940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16174948497) (lf 1022435872735952918) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 990910675210141716) (lf 679987) (lf 679987)) (lf 9060139036)))) (node (node (node (node (lf 1204359) (lf 138546786828295) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 8855419039062914973748) (lf 15637749925) (lf 15637749925)) (node (lf 14564237461) (lf 124809334964250) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 891795194289553430) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 1026943867054456837) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 138546787582006) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967399051418) (lf 1022424879901212728) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1974497) (lf 828752495416639524) (lf 1974497) (lf 1974497))) (node (node (lf 1677910037) (lf 1080966172666970140) (lf 1677910037) (lf 1677910037)) (node (lf 137451504222362) (lf 8486529214475047567450) (lf 137451504222362) (lf 137451504222362)) (node (lf 107598678076773038304280612) (lf 666609714691473420) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 999913472794427454) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 8855274920576303972398) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 1022439170599796748) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 999920073085534222) (lf 2056363) (lf 2056363)) (lf 3539303))) (node (node (node (lf 1105927) (lf 1144009971924451374) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 1080962874669400116) (lf 12550758563) (lf 12550758563)) (node (lf 52232641470535) (lf 1130512368859136032) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 7674566195271317061658) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 131950456012912) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9371927876426256826426) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101321435) (lf 16846127164) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 1044926379994890278) (lf 3195149) (lf 3195149))) (node (node (lf 14563877013) (lf 1135026961187029020) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 9298185957018279116896) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 7969714092754625363980) (lf 135805324288167) (lf 135805324288167)) (lf 3350935)) (node (node (lf 11476983971) (lf 9298140893534214635566) (lf 11476983971) (lf 11476983971)) (node (lf 14966988943) (lf 1022405086275698708) (lf 14966988943) (lf 14966988943)) (node (lf 17114718439) (lf 7674566191972782178324) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456438) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1008923970718318646) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 1022431475628900388) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 999883785980330010) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127763) (lf 1026916379263352860) (lf 1812127763) (lf 1812127763)) (node (lf 31339772796951) (lf 1080966173204283450) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1022439174357893188) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391))) (node (node (lf 14698111115) (lf 1144040757645852700) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 1080989262948466788) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 999920072951316492) (lf 62129454227497) (lf 62129454227497)) (lf 3260753)) (node (node (lf 1368103) (lf 1080959576134516782) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078722576) (lf 1130488178931875862) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175145137) (lf 990893083023835156) (lf 16175145137) (lf 16175145137)) (lf 3383707))) (node (node (node (lf 1006739467) (lf 1144016568994218042) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660497424) (lf 1080987063388209206) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14564384969) (lf 1022418282294476848) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 936836688792485920) (lf 2089087) (lf 2089087))) (node (node (lf 10182836929063844724740) (lf 1144013269854748700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750265880) (lf 9371972927815693402198) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305041) (lf 1044959922079203408) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 14764458044) (lf 3195173) (lf 3195173))) (node (node (lf 10805797015) (lf 9297969756748374245422) (lf 10805797015) (lf 10805797015)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 1080992018976014504) (lf 738668408375377934) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162463)) (node (node (lf 2751782949) (lf 8043618184630142189620) (lf 2751782949) (lf 2751782949)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 6789122477532624715798) (lf 2007267) (lf 2007267)) (lf 117656804573212))))) (node (node (node (node (node (lf 155655) (lf 125353251864604) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 9297996781644673400884) (lf 3825541157) (lf 3825541157)) (node (lf 1728659) (lf 1022418280818081818) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 738672806287671318) (lf 2023635) (lf 2023635))) (node (node (lf 10403029131) (lf 1080981565829988359) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 1080989262411497526) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 1022424879364341808) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 8560172043696106668064) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 125351036895260) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9298239994716249522262) (lf 1531963) (lf 1531963)) (node (lf 8302034753247350751392) (lf 1044959922616074328) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 120960775290940) (lf 3227943) (lf 3227943))) (node (node (lf 14966595727) (lf 1008901980485500974) (lf 14966595727) (lf 14966595727)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 792711603903922190) (lf 909411) (lf 909411)) (lf 3490145))) (node (node (node (lf 1597587) (lf 837765192095219719) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1008905280631341108) (lf 1400875) (lf 1400875)) (node (lf 1098997070428668052) (lf 1022407286104293408) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549861) (lf 936831191234363414) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187983) (lf 1035953267547095140) (lf 1187983) (lf 1187983)) (node (lf 12550840499) (lf 8412679170193105797178) (lf 12550840499) (lf 12550840499)) (node (lf 1810651) (lf 1130525564609478712) (lf 1810651) (lf 1810651)) (node (lf 3416479) (lf 990888686185218086) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 1008923970718318620) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 9298194960918998990938) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004484) (lf 8191020978444014092300) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178809) (lf 122060555403326) (lf 3178809) (lf 3178809))) (node (node (lf 1297089471455658008) (lf 8265105211006091182126) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14027366541) (lf 1022413881966198798) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 1171591) (lf 1135006071070359604) (lf 1171591) (lf 1171591)) (node (lf 11879620749) (lf 9372080995515052818484) (lf 11879620749) (lf 11879620749)) (node (lf 122610110882003) (lf 124809335013408) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 747682204699901978) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715087) (lf 1144046255808168048) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 9298167921729048674362) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 138002668585022) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 882802288551755824) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 123153356161052) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9371981940512506298464) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 990888684440387596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260741)) (node (node (lf 10773132748219717271556) (lf 9298167915131978907694) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040845455) (lf 124804502355988) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 7231862348601457147924) (lf 1958063) (lf 1958063)) (lf 3473785))) (node (node (node (lf 1253509) (lf 1026922978682372154) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 1135024762163740726) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061472918) (lf 1022418281623388198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 990910675612794906) (lf 2072827) (lf 2072827))) (node (node (lf 12013707411) (lf 1144009971319816220) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9372080998813587701818) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315920) (lf 1022435875957178438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 936849882932019256) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477275) (lf 139646433427484) (lf 33537319477275) (lf 33537319477275)) (node (lf 14430052551) (lf 9372081021903331885156) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 675618013457858574) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178841)) (node (node (lf 88858040197222780681601030) (lf 9372080992216517935150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712273) (lf 124804636573718) (lf 1712273) (lf 1712273)) (node (lf 958547) (lf 999880487445430292) (lf 958547) (lf 958547)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 126452897726492) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 8486466143189543338036) (lf 7046897705) (lf 7046897705)) (node (lf 14698569923) (lf 124804905025562) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 8191102048734865047574) (lf 2056371) (lf 2056371))) (node (node (lf 765696608578928779) (lf 1026940570868416602) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1450153) (lf 1080990361923141686) (lf 1450153) (lf 1450153)) (node (lf 12765696389844702937114) (lf 1022435874480783408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1148555360443678942) (lf 990910676015448096) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256777044238889312262) (lf 138546787041308) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 9372081014206750490710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 1044959923018727518) (lf 1892579) (lf 1892579)) (node (lf 3522863) (lf 127558113624124) (lf 3522863) (lf 3522863))) (node (node (lf 14966513807) (lf 1135002771930923054) (lf 14966513807) (lf 14966513807)) (node (lf 14564270279) (lf 124803965485068) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 78069486813198) (lf 811051) (lf 811051)) (lf 3391845))) (node (node (node (lf 172037) (lf 1080959577006932014) (lf 172037) (lf 172037)) (node (lf 1433771) (lf 8855464075059188760628) (lf 1433771) (lf 1433771)) (node (lf 52232775721043) (lf 1022418281220735008) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443547829) (lf 1044917583901868054) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 1135032459349426276) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9298122885732774887482) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 124807723647036) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 936839987327369254) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 1135024762163740700) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 9372026973210245202010) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 999920077514719312) (lf 3309881) (lf 3309881))) (node (node (lf 1319065) (lf 9298122879135705120814) (lf 1319065) (lf 1319065)) (node (lf 13960249484) (lf 1022424877082640398) (lf 13960249484) (lf 13960249484)) (node (lf 8523735143) (lf 7674539170375017906196) (lf 8523735143) (lf 8523735143)) (lf 3457393))) (node (node (node (lf 139271) (lf 125351036895237) (lf 139271) (lf 139271)) (node (lf 11409850508) (lf 1026922976333217846) (lf 11409850508) (lf 11409850508)) (node (lf 122610110881943) (lf 1044959918857977888) (lf 122610110881943) (lf 122610110881943)) (node (lf 139654554501334) (lf 990888685379911706) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 1026922977675739194) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114587355) (lf 138003608223806) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 120958090706992) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707979) (lf 1080989262411497500) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953940559313576148996) (lf 1135030259722158176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498665) (lf 936825693676208140) (lf 57731273498665) (lf 57731273498665)) (lf 3211591)) (node (node (lf 99517145063587) (lf 1026916380605972526) (lf 99517145063587) (lf 99517145063587)) (node (lf 130856783577230) (lf 1022425976996937748) (lf 130856783577230) (lf 130856783577230)) (node (lf 13577312605488510992432) (lf 7231871355800711905300) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391869))) (node (node (node (lf 1384593) (lf 1035930177937129530) (lf 1384593) (lf 1384593)) (node (lf 8781442908838841073806) (lf 1035947767908483126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769417) (lf 1022425978204897318) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 738678303845810208) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 981883680853491740) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8412724221582542372950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321437) (lf 1044959921408114758) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 972878680487870520) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 7896017207143898185774) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 1135033558257041510) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 6493947546356924235790) (lf 132506789388489) (lf 132506789388489)) (lf 3342681)) (node (node (lf 127005338427555) (lf 1008905279020384308) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101206673) (lf 1022425977131155478) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 120956211675156) (lf 974899) (lf 974899)) (lf 95666571690012)))) (node (node (node (node (lf 1138821) (lf 8926461980) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 9371909858729212428340) (lf 15637749927) (lf 15637749927)) (node (lf 16443482329) (lf 1022431474957811738) (lf 16443482329) (lf 16443482329)) (node (lf 9224480056518695862450) (lf 7674674279463350894614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1206980094371930116) (lf 1135026961187028999) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16174686377) (lf 131949449314358) (lf 16174686377) (lf 16174686377)) (node (lf 122610245066907) (lf 1044959919931719728) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089185) (lf 747687702123823140) (lf 2089185) (lf 2089185))) (node (node (lf 14429642899) (lf 1008908577555300380) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 1008926171352268890) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 120959567183934) (lf 3260721) (lf 3260721))) (node (node (lf 122056529363086) (lf 8264979110216524578862) (lf 122056529363086) (lf 122056529363086)) (node (lf 15638012101) (lf 1022431474018287628) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 120955809021966) (lf 2056431) (lf 2056431)) (lf 3408231))) (node (node (node (lf 1220741) (lf 1135002771930857479) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1035926878395613236) (lf 11745452195) (lf 11745452195)) (node (lf 65427317923927) (lf 1022424878290599968) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147495) (lf 999920073622405142) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957263) (lf 126452763656294) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 8855419042361449857082) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825364451415) (lf 124809065988156) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 972868784883220518) (lf 3293449) (lf 3293449))) (node (node (lf 14563877015) (lf 1035947767908483100) (lf 14563877015) (lf 14563877015)) (node (lf 1515681) (lf 8486529217773582450784) (lf 1515681) (lf 1515681)) (node (lf 108203214782563297027211302) (lf 720652910220017676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)) (node (node (lf 11208532131) (lf 8486484154289517969454) (lf 11208532131) (lf 11208532131)) (node (lf 14966988999) (lf 124809334865934) (lf 14966988999) (lf 14966988999)) (node (lf 17114734831) (lf 6789122476433113088020) (lf 17114734831) (lf 17114734831)) (lf 3424627))) (node (node (node (lf 335897) (lf 9060679734) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 1135009369000722486) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 124805576114212) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 936833390257618970) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 963865983540641820) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1035930176930496570) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827031) (lf 1130517868833275972) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 972874282441359408) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 1080990361923141660) (lf 12550627475) (lf 12550627475)) (node (lf 15369543875) (lf 1035953266674679908) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 120955674804236) (lf 66527500754985) (lf 66527500754985)) (lf 3342663)) (node (node (lf 15369314469) (lf 1035923579860729902) (lf 15369314469) (lf 15369314469)) (node (lf 1513262256791027728) (lf 124809334915092) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194289) (lf 828743699323617300) (lf 16175194289) (lf 16175194289)) (lf 3506557))) (node (node (node (lf 1646761) (lf 1135009369605242938) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 1144034160575987766) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 124809335062566) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065690684) (lf 828750296393383968) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1220629) (lf 1080962874132037660) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9371954913417183887446) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025113761) (lf 138003474939984) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 999920075904106552) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962132) (lf 8486313017503677579310) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4899528773) (lf 1144046255204139120) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 6493974567954688507918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473755)) (node (node (lf 1035923583082487942) (lf 1135006070465806388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 124809334931478) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 8191327227616722354196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102258473926661)))) (node (node (node (node (lf 1204363) (lf 138547525812252) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 981883682867068980) (lf 12416589993) (lf 12416589993)) (node (lf 14832672917) (lf 138003474497562) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 936831191234347030) (lf 8121131061) (lf 8121131061))) (node (node (lf 1215980696489771014) (lf 1080987064931844192) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959857203) (lf 139646433427510) (lf 3959857203) (lf 3959857203)) (node (lf 1126020867820241050) (lf 1022431476971077688) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139654890127584) (lf 7674674287159932289060) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 2214797335) (lf 102262634922012) (lf 2214797335) (lf 2214797335)) (node (lf 1126002723126591642) (lf 8855464095949909688410) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 666609714825691148) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 1044949469739221054) (lf 3408183) (lf 3408183))) (node (node (lf 53328528777241) (lf 837765196256067630) (lf 53328528777241) (lf 53328528777241)) (node (lf 8560262142083443769540) (lf 1044959917515800588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 137454927233194) (lf 5903633724897170210836) (lf 137454927233194) (lf 137454927233194)) (lf 3309929))) (node (node (node (lf 122887) (lf 837768495663366196) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 9298239976024551850036) (lf 12550758539) (lf 12550758539)) (node (lf 52232641372183) (lf 1022431475360464928) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 7969714100451206758426) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 1135039056419192944) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 8412724206189379584058) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101321435) (lf 138003608223804) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 8191327237512327004198) (lf 3244301) (lf 3244301))) (node (node (lf 12416458905) (lf 1144034160575987740) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 9371972933313251541088) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 990879888347234316) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 12013854883) (lf 9371927869829187059758) (lf 12013854883) (lf 12013854883)) (node (lf 16040730767) (lf 1130491477332590612) (lf 16040730767) (lf 16040730767)) (node (lf 1958119) (lf 7969714097152671875092) (lf 1958119) (lf 1958119)) (lf 3375481))) (node (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 61026049777679) (lf 1026938369496236086) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 124809335046180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1044919782925123610) (lf 1024123) (lf 1024123))) (node (node (lf 5570224147) (lf 1035923578652311580) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930791) (lf 9298239979323086733370) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690018385) (lf 1130525565414785092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 990906279042613296) (lf 3211543) (lf 3211543))) (node (node (lf 14698373275) (lf 131949449314332) (lf 14698373275) (lf 14698373275)) (node (lf 12027664485213765386246) (lf 9298240002412830916708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738633) (lf 6124985643284297842702) (lf 66527500738633) (lf 66527500738633)) (lf 3293521)) (node (node (lf 56628003282983) (lf 9298239972726016966702) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396716473473078722576) (lf 1022405086409916438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132506789224625) (lf 8560117993903508357140) (lf 132506789224625) (lf 132506789224625)) (lf 3408255))) (node (node (node (lf 1812045835) (lf 1008923973335646294) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 123153356161078) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384921) (lf 96763667513392) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 972865486348320800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182836931263069331460) (lf 102258474139676) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308765289616048152) (lf 8855473100950141190230) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101304993) (lf 1130531063778312272) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 936856480001851452) (lf 3227941) (lf 3227941))) (node (node (lf 10805797007) (lf 9371756733043346669614) (lf 10805797007) (lf 10805797007)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 747675607495917582) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 3288670247) (lf 8264979113515059462196) (lf 3288670247) (lf 3288670247)) (node (lf 6107586579) (lf 1022405086678351898) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 720658407778156566) (lf 2007251) (lf 2007251)) (lf 119855827861532))))))
set_option maxRecDepth 524288 in
private def p29443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172800c05d2002071a814c7910f8a1f4a813c7670dbb1f2436e47b58fa21ed42fb500b834a402c37050258ed21b4e3e586d2a0470e0423c50218d7a1ac280fc6f50359407638c877f0d99406e06c810aa0332d4c58c84b715e9405e19889a0a007295c8018aa0a02b1f84390c7c50e41404e3e287b78f6e17da3b5c7bd0ed54046378900f8f921b12806c76b20171ef437a50098f361cda803c32b15411af63e586bca00b0cb4801c32f131d30360698078911f052c606488d911e223403c50018dfa1ac235ac05d0d6a1db27ffc05d07be3fee7fd86b29ffb1dac7fdc7bd0eb53fe602382748dff1ef437f4ff7819601e214cc14300f10a5e14c829700f13fd614285bb04e110ae10281c68847108c2ff842a9fe719ac2e1868f0c0e12627f8c665065a1e1a3b1c7c50ec53fbe06a80789fdb1cfc39d4fab850609b23cdc7b10f351f6e332832d1f551a063ed87310cc21a042f7830e9fd722d43e64fe987f212c42454fe78fa21e0a7f2c63d0b5e19fa7dec6711f793f8e30082ad08420d4c0154fe18b8e167a7efc35b07653f761f283cc9fb70e5c03c431f8cda3cdc18f4fd98dee3f5e35a805c9e6f19b411e823f1e6d1cae3de872a9f5b08742bd472f8efe1cba221c3f908851e9629f85788d5b1ab433f47738b5619fa2c9c7a50b251a9e35387ce8d5b198c3ed87df0d5a1a9c3e687731f5a160c33b4fd58cda08e418e4fd3815a0f3a7e8c35b07591dc633186710ee23ef27d1c6010c2a10923b8c7710cfe1ab42f28fa29f9f1f743b84fbd8cc6123c24685891f791a1633086848f0f190434146718cbe1f6c3ef86ad0d4e1f343b986708d531aa43c34671891e12342c185e70ce13f3633e869e880f0bc413b833a880b1014203802a864319b41904b558cda1a3a233c66d02be2d52230c4670c0e11827e5c5b30cc2190419886809f931984338870f1f8f198431e85af0d013f1611085788a6f142c29b4fc38a1e16fc1b8864d0a8d07ce287851303e51e8635687a10b251de635487789f831f443b94f519ea21dca7dfc7990fc13ef62f6867e9f771444289802a9f73173c3e787d10f551ea67a287a89f6f16ac7dac6610d0106fe0df81f89f6702b411c82709f6302741e64faf8a1a3e1a387cf9f0fb51aae355870e8f331f143cc47a38f46164a7d6c6630916179c33a4fab85420c3a7d4c22905420c5a7d3c5a31f4b197c338467f8cc219fa7d1c7cd0ce13e863b88f9f8fba1f32131c6610d0e3e74131470d8f621c327cec70d0f621f8a7cdc04b03e217047b84f9985fa017439686b58f4e1ad216cc039042206dc0ed42cf859e180416c4f97824a036c07c81a702ab1b4c3e586f282a7055400581529f2b02e40d14f9381d2039c30b444d854e0c62223c447089a185a7c8c037027601e2014c53f072200a27c7c2d3059e18bc10e85789f1b18c41694f8b842608441244f8998760de461f4f878cda08cc2cf4f858b7e167a014c04b00513e0e025821500f13e0607281049eff082c17d4f7d81ca04ec0824f7b845e167a014c1f500520dca7bcc04d072201e27bbc0e5059204127bac39b0bb615ea37ec7cb0df93dc61088f708003003400081c69ee70ccc7624f71809606dc0fa4f6f8096084c0fb4005801e0014000805d06be1abc3a6c7c90e9919e635687cd0cf13db632f87310e721ab435487cd0ef2123424785e70b0619e27afc15f1e753d0620184a30cd612f424c4f398b8e0f4251ac15902ba00aa45ac7dd0e6122ce51a8b230cd62db445a88b31e96051c0ac815d02be2b542688f39096a2bfc7a089d5065e16cc1148a8f1ea719841508641062e3d8c3404f41815a171c1e8836b0056144c11b859e9e73255c7a5815f15aa3ce40a384a91e813ce6268866b1e723d4a7a0cb6b064e3d027a9cf531e4d3d4635387de9e9719ac268840309413cfe33584d1093915d62ba84a09e7b0dac0154a35946a2da279dc66d1e7928d64ab8a3502962b54336814716da12cc33086351e7e1dcc35387df1e7619fc2d98f5113a93cfe5b6863512ae28d40a58ad509663d2c5b5861b1e7d3d2e4ab8a3502963d2c56a4a3596da255c51a8ad51ebe0c9c7a447338cc21ccc39c86a70d521f7c3bc867f0b12123a7afc4b31e823d265b586298cce18a47a44f419ea63d7a51acb6d12ae3d0435687cd1e9628d45b54f4b9e963d327a9c32d151d3d0625987db0ee219847a0867f0b123d4c247814b15a93dae15382d68a4f14342934f698cd6102426584989eaf19ac5aac4090996128251ac6611eae19d430c86230c4228d45aa8f6783b23d96286835b0a593d7e3308f5f0d5a1f3433a85e50bd21a0c1888f638fbe3d863e887329ebf198439887db062217bc3414f5d853e0c3a7adc32712ad3d661cb857a9eaf08cc3368319054e255c1948a349eab19843b887730d5a1a9c3e687df0ce215fc33f4f3f8cda19847a987db0d5a1f3433885831e7d3d4e33686610cfe3cec2c485b3091e27540a38f5184720c827a7c6c50f921d627a6c66d04660c627a5c66d0c023d26256867a8f471f443d14f47855a07d27a2c7dd0fb53d0e314867a9e8318d45b44f3f891e051c79ec23306393cee5478641055a22d4341867f0662169c4ea8239015a09d4138821303e90c7e24f8615063d3ce625784b50932102457f4f37893e15d62078411005515ce2b980770ae9) (ReplayFast.packedGroup 6 0x404a876c585062943ae193832511ed43a6117824ca1cf08bc13850e583b20b5a871c2a7209a113282fc62f20bd43867d2870f0d0542de193814b216d437e3268616a13b16fc84e50dd8b1a122a86dc5c30d1d4366042802aa1af171434750d58b66275283dc62320f5434e320863b16ed4346323863b1609433e3118f559eaa3ef2866c1d90a51432e7df9032a193142c3229012a18f0a9c18d50c58ce21a0a861c23f063943062a485449ecf18b47b350bf8472113285ec3290c4619d285dc6b70f993f667ec81a2a1731acc364444586ba111285bcf6d062142d606683aea16742cc51f832315bd42ce1948327140507de10a81f6a163100421250af86a61082856c1d90a5942ae2c18fa4a1530e1c10790a79ff60f62852c6350c364242851c5a50c423e92850c2330899427e0e88248a13b0dc41e4509ba13213a2848cf550916160c2c49090a1331e0c3c086a71e8a425e7d2857f0cfd4256362851aa1271de424650918cfe423e3ef908d8d4e3e92845c5a51f4942261ad905d09e20eb2843c46b0ca9421638786729fd3129c201905d1fd20d6c1ce8485027a10a2841c5bd0c920e3c1ce8542a10316f432485470a86085c2be507f8802108283ec21703e141ee1948672a0f30d3439e805ca0ef187428d50758caa41ce3ae87bea0e3152432a506f847209d2836c6a70f8141ae30e854d0cad41a61388273046e07d2833c7190d61419611c8318a0c714341ad84271f260412830c6b10e3209fa82fc1d905a1417620184a706b6108282dc10d20b31b7435250578c5a149a82ac4ab06b6100423d862d0841411e1f184ab1fa10a2e145828700f140ae25384030931406e3168fe986b6149a7f1cfa10ce93ea611483270ce63e5e7f583129eef112c24244a5894a12627aec2210aed0a46148828f00f13d4e3588e3b8e320a023eec46d0ca91f4611483168f9708842bd47c9868a0dca3d1c7a30f2d1f161578fe28f2700b43c942638b66098a3e1c1631f2d15d633585748f7b0cb47a947bb8a16411a398c1710e611ee63328f5c8f67010480d47b18a1640aa3d7c6611c751e9e3318fe8885700c4215479586563ea23c3c6610f0d1e3e09d8f7686271994189451b8a12146a07cc02f01f114ce2858532839300c40e441cb8062072a0e3c031038d0d36019834c869f00cc1a74095805a0252049c02d0125025e0168096821b0104086410b8082042a088c0410221043e020810e8213010408440fd805e03f2050c03f0141029601f80a4814700fc05141e9808607a20f5c04303d5079e02181e681ff00bc07f435180660d420e6c031039903ee01780fa86c301141b04363808a0d8a1afc04506bd0d9602283648d07198434145358a1614d23c4c7d10f1d1ade3ee86b68ebb1f743ca40158f4e00523a3c7a70e8d1c063d387008d831e9c36047178f4e1c5a365c7a70d951d4e3d3875c8ea31e9c3a947458f7a1d12383c7bd0e0d1b863de86e08dab1ef436a473f8f7a1d42392c73f0e491bbe39f86ee8ecb1e243b246ed8f121bb22c9c7b10b251e7e3d887ae8f231f143e1471d8f8a1c723a5c7c50f211cf639e874a8edf1cf43b747618e7a1d823abc73d0ead1dfe3bf879e8e331dfc38c47098efe1c22381c77f0e051a8e3e586a28e871f2c3a146e98f961ba2350c7c90d411df63e4877c8e0b1f2438245f78f7617da35cc7b90bed1ade3d985f680bb1ae402e46b18d6e0172357c6b100b91a96357805c802b1a9400a46a38d46005239dc73b0e7e1f9c343430f8cca0c3a18bc665062d0c463328310862b199418a46778cbe19da343c6610d0d123e331848e8917198c245448d8cc61232248c66309211476284851c8a3f142428f50398a2240e281bc3e5206d414e1178ff49fe7133c7f941bf809606fa7cdc2111f353d0e3338f42a0a308cc1244fb38b8e3eca226c66d08993df601b8f7c8053085c0144f81806e3e027bac2231ee907c602581f083eb012c0fa41f9809607e21b9c04d06e51a3e334868e83ef012c0fb4f4780963d1a24ec66b0939126e335849a894319ac25044998cd6126224fc66b093d070628981c0869314441a44105806e04122a3c50f0a8d046602481188a53143429445458a1e15122a1c50f0a85076e01c81da863319b418c431b8cda0c6a18ec66d063914ae286852a8a5b1434296467b8cce19ea821c65f2085410632f904083e7012c0f946a18d4200521a3c3730a220d1c30b504f8c2e03d4825504d8b3608fc11e8617081b102c206802aa097166c0478fbaa0933a9476182e31c21411e2d78534a08b011c025826ea087198c3328abaa083198c3308b34a07f16cc2d789d8a07b1004213503b9aae37bc0b78e84a0730e3c1ca8348a06f16e41e746798cbe19e281acf450f1940ce28585b10c8a40ca7f3c4ed0f9f3f9c3e7503383ca14d27cfc29304a11a0632f86809d3b18842d286738cbe19ca74bce9d1c0e0b8c74b46758cbe19d27aec2291eb938ee1fc84b709191a063398f9f0d0134de25b867e9a631cc469b81691c751cc60b1816f1a6119e633c87308893112430b50318cca08a4195830e8f6f1f141fb87b6a05f07f463d5021a04201723c9c05d2042025a362c7b10f25027e01f87c90d8a027a816c03f013d40ae2d7853287bb0f740d5875d0f4e1bda359c7bd0d66017237cc761034a1cf437c4ffb9ff6)) (q (ReplayFast.packedGroup 6 0x1f343c88f451fca237c8ea90f523f2238c2a4846b0c6a19528e9c3e52139422e20888e723e2124c47291d511c618d47d2908b0afe46ae8d587bea117475417288e10c6a422c46e91eb23ae195a8e8c50f0c9a413287cc42707561092220c44109ae235a826c40121f13cde31f84c587f2424224bd0850cfd124e17291d2888312bc17288e123aa136c473863f09a223641fc90910d322392208c2e50d2a2382172c4c508222364303861505ca239c3f687ef21b6124c24b8f370641104620884af098a181c17290db11cd1046208844111c52d562e184db16a9110617288e723a2236c26286070c2a0fdc2ff82e511ce47543f687ef0cda168c7d287cd1f9e12340a385c30882235c8268320888347542d18fa50fa61d8c9029201088113168ed88e511c6168c8ff88d705ca239c8ea84c50c92237c2a892050d2e236a902c63908da480e7d291fba0da1952262c2e511ce47ec46c85c323b6239447191ff11ae18e42d183f923aa131446d846d1f4a1f4c3b1879108821954900c35d0a9215442a188de898b170c2628b54a3ff0b9447384d505ca239c32590daa3fb00940f851fba3f647da8edc2e523b547ee17284cf11cd474634988e4a35b1d743e644bd88d6118a208d1d105cb46b446d82e511b212f4208861523ed104625e91f70fda1fbc207841102be0c8411e823f005547de0af84a085cb46b446d869b11ca168c8ea82e51f4947d61ad91ce85cb1f543e987cd0f363d148fb83f723ea0b9446f51f58b5646b446d869b11ca1f347a28d3711ae1f54260879f0b4643d42a485cd07a64272172c63d1f8e47d417251f7a35a236c2d587cd1e8a34dc46b84c10faa1e7c23d91f911be12ac8fb51f986e2193422f51f78b561a6c47285a30366141c1e988e30aa2173269bc63f1a6d407e359901e85cb19848ea850b0f76404c17288d2a3eb154447151bb8ab219528d6d1ad0b5647c433f87df0d4e46ec31488e4a3e312d48f888d6a3e7057c18d44a989523d0a8f8c4b308ce23628f7c34b0a3547b67a28fe48fcf3fb43f38fb49ecb18b47b251eb852608cc12488d303b2234417a88e2a3d316d446f51b9a37219528f3c65523cb41cc29951e385563e4c16b51e19f6a162c18751df8cae1e443d646b98b261ae28eec7d70ced476e34988e6a3b3152413b85cea3ab1864471861d23aa3d9446e51d78a92406a8eac61d0c3e23740ec88d0a3a71a6447047a98b5618d42ac87a91f69474634b88e6a39f0f8c1d651cd86a60d228ded1bd0b4647241938fa50c36267a8e5c60905a147262d18676a36346c43f151bd8b463e9485091bca38f149421351c583b209228ddc5a3237646cc7d2861b237a42844cf51c38f121eaa894d1290fc147068dc8656a37f156428d51bd8c36188c4bd51bb8b463e9430d88e2a3731e243e05095a12a1f1a87bc6c521ed46de7a28fb4a36b094412681d1046a00aa8d9c3270ced46c63cf85cea35f12cc0a38770a35b190446951ab9e8a19fa8d4c623064a19ca8d3c5a30c463e928d2c35b0851438e33690e28f531ea42e651a3a06607943ce872505dd468612e81e69f0b3e141b9519f823203b607780ed0c2d46762e38f7a8d9f0d7c3ab86cea33702dc04986bf0e7e0d7a8ccd18d0d49465e06c80fca32b030437c83d6a3271cbc36c516f86ee0cfc07d916f06991d263818748a32314c40f4518f85ce14c40f5518d8dba04228c5c02d017a1a928c4c53b08a20dca8c3c0b9005a010406c86af230b1b4c8c1c16f01f5460606d816301f545fe1ce852d0af107160e2834ea2fb1d5c373517b867e0d32718c045008238c28bcc5bd0d1d45de2bd917580e612128b9c06d090945c6084801103cd45be39e86daa2db0504242516b8dba1eca8b4c083013d3ee62d18fb8a2cf0df4359467b86020cea315c62b0cf543ce11190f2a2cb04a406c843b0219458e08e80d901f645868ad902ca2bf1e6c35c515d85560c128adc6d50d9145660788616a2af036407d515581f6441c3d9515387de12128a8c1bb03b50b3610e80251f260b348a7c52303b5453610881f0a29714942be514980b2015402d81c70e061b64361914781f245160058092a283016402a800d002245028a1c53b0af14506049910101f544fe0da81c8a27b036c0b480faa2770b8c0da81eaa27301f481680930d7a1b1a89bc0f9220e042a2f9c07d014117ae2f585f3226b3ed4899cf63061d44c626884a0a233103488c845f1e7b045c79e512f8432076a7dccfb91f49431625990c4a25b047c76e80dd0d921b84085512b8a5e15e27edc03b1fb544a63c886569e1312dc85244418c7211b425884409e033c2478084e31cfd449e3188405084d449625a84b71621448e2bf8fb4a24318ec31c8a66a23f1adc3df4e73816a02cc7394edd810640b26bbc0c1016e35da1edc38506fe3b721eac3d500aa0f6a88ec38519f9446e31b861b0cae1f1c3e0879b0d4e14cc2bf86729dbf39d477084e51dbd44662068462a22f18f47e38fbf0f61445607a802a8f930e2c3e451138462167a888c7910fc1443e0da81c6a21b18847e4510b8e1e42f2884c70f0ced441e36986dea20b16cc34351038c3619d2880c6c10dad270e2d989c2a1ff18d434150fd8bda162424550fb853a0baa87cc6310c2d43de0e1851ca1eb16fc32683710a8543ce1ce857ca1e30c943dc50ef8c6e) (ReplayFast.packedGroup 6 0x148c708805b03f6321419f9309069e3b3428a814326060e74987857922ba474298cc53d03e94c2621d8057232e1b443a69308a62f05bc0d6c1ad228e1bca98ac4fb1d9d4c4e1d58ecea62304ec182530f82860c120e2c33f00b610ec1b1874f0da61d0c0e2530d8a7e07d2806d00d03554c2e27284e11d960edc768530980b60cfc1af41c580b6015c0e29196a60f05a4937530587220dca981c14326030e7497fd2d309094bf629381daa5e705a41d58d44a47f48fc0d1452383f6148c761813525e54bee00e80190726303297cc435030a3b42291c1fb004a32046428201040e083c7528e9b1da607d429e80ed0c62148a97ac1631ce14bce182813525f23b4c15980e31ba603ac72581fb01ae007400c92f325ea01e40d88e70a5f30acc0718dd301d6392c06b820f1d864bd497bc3371ce14bd602b805302c649e607c86d324f14bce02d805701ae0e441cb8ec91d8e03f436b874722f54bc6077802501da0b0c8a752ef83f61b743a680d7004a10ec08683650a5e0784976c1f51d494bae32992e889ab192c26a90daa5d30cdc76152e786f20d7a805c11f2016042a972c22300f14b8e76792e1882a3b1a96fc72f0dc94a1608e929925094b7676592db8776361296cc07d25af02c481652d58de606b2969c4ab1d9d4b461dd8ec9067e10fc1af52cf843a3de2281c3990a0612128b3c04522cd0b2e00c801d00f10ac60dd82b0802f005c00d807885870b2c1618616a28f1af48a35193a32603fa966c0411fb14b2e3da87970a6d4b26022833f20f11bfe02d914103921bfc38086bf0dae4b1e049800b01f54b1616181daa587088c2bc52c18b7e15128c0c12523014afe079840302c10226044859ea57b00bc0d686f30dea1b4c359800701f54aee12e80a0a4f700bc93d52b9805e04a41c2927aa56f0cfc2988360a56b01f404a52b3880211a2958c035019a01e21dfc3bf0b3d4abe1bb833f06be0d343a1874ea55b134424c52ab878a167a954c3750e8245ea953c43b02154a9606d82b901f1498e1009262a2970e5c8a5500da01a11ca291c52305b14a8e35892a18e5e0bea94fc70903d54a7610382e105f54a6e0fe81b503954a6688380faa52f1d447eb800306bd3ace05f8eb282ab06940aa80faa52b00cc1c08fd69a2f020c05047318e62345c0b38d1c9817302c0b9816717054a4e21d8bfc8f1314743c48796a523341c2708d0ea51f022c7dd512d816644b2946cc1b09ca305a62ac59b2519314e62a8c5319320aec5e24bb381662eca946c24f24da0932945c5cb187d4a2615b812701f14a1e08e928581b20422931c2df05f5497e92f8ce106fe33f2817d263205e318a941c011038d4a0615d910ea4ff17742b9527d825a04945ea527b9fae1b5c07d52798de6068a605cc0b02ca2e3a93bd16b0d4949d664c8173171949ce01c8035049d49a62cd86130a1a144c2fe824d0492482493452719fae194c39682fea4df01fc049526d8a1a144c897526b818602d45d9526985a6076a51bc50d0a1e194c51b526785c62fb262acc55178e0ad45e04c55856e0ae462a52658d3215ca931c20904063142930c0330062316292fc3870706335292ec1b520012eee92e817102ce2eea92ecbc702c6302a92cd2590d5d496e05c80c1172d48f691e8946a28f1b4c8a352598da603fa926d24d171e05bc5e3524d82e2493292bc59507914956124925385924842928ccfd09ca341a927cf8b03e949360b98b7ea44b172c912524ba496325c0ff8c7aa49708341018c6488970e3c2254d039a0633c42708cf89a0713942718d02a4932f542728bd0a48f30dc0b18c12a48b172c64847a98b421ea290fc50d0a1e487a813c10b204e11ca90fd21f245a490e2a88559129928de51b8a310a9628f28edc13123b5490680780a0a47f463437852118a1a144c908523d8a1a143c4a1854d128148ee65286531a0148e691c8b370ab22d0291cc54d0aa22ce291bc517186d48d608f810aa4671d1c3715231808a01045f7522f8c0a184423283b708c548b6286850f12ae15344a7522b99ea139468052298a1a144c10e81daa44f12c41fc848c8897143c288844b06e5489612b9060a4470fe4864522185c62f7a904c0372411487e286850f243b25444af854b12b1486e286850f11ee23d42a588f2a4331434287806500c615da90bcb9b02de2f5a759c6b31d65419e833827aa42b05740ac8fbaa4271654023804d07a1484610d81daa41f04941019186a41b30bc61382b91779482e6758d0308762fe2904c0e5010e3eea903c77b1fda0c42900c5ab0c6a3ed2866c62f219947fe25b84b3154947de55184b515651e961c887a48d6b1ad423951eb8d621cbc7bf51db81c604123d2c2170f49115e22b845d0c2d3ace37a81aa9aff08540fa411981c604c408c42ad855a096412e8ea4855b0ab412a8d85031a3b42156ceb3031a35fa11ec2ad047a0c628eac139020946fe2a3907d0a8542d6296821d0a4d1fb630e91be8bb3034c85a44938bc20cea220c5d90b3d1046024804703350b963f787ed05ca2384220841111ae1a544738493096e2364262c15f23d6476a249c41111ae18fc24988e523aa47dc26288d8a3ef11048f8c40323ed476e0af91db064147ae30a84a0a3b708f411f857488230b9447084110d3a236a845c6411f69104620888e7088247c4200908b0fa6))) (q (q (ReplayFast.packedGroup 6 0x185c763845106fe4b2476443db81a63b2c057811d008200bc0e280d7070a3f5c36b80fd05724ba20e3cdd300da0b0c1668e11023a3a6c0e280d7004a050409f8ecd1d860ae407e86d70e02071c88780131d4a0f6c9868ec887b70dec29e42f3859a384408e81c5003a05a46a28ecf25620ea49798141027e3b2c7638ec307b60ae48cb86d70e021d1c0e3801306990b3600e80eb1c96058c0b48e711a8a04cc95842c386ea0e441cd839d072e3b247658ecd1d8e04a41668e1101d60b0c97a8e4a859b0e7476683971d8e0e44764833f07363b2c21d82cd0e9a4b9a161c02f038a060c9698d8480db374c01781c5003a0b0c70880eb1c960bcc0368e7102664ad47c281691a8a3b3c958818307524bcc1c88d851d963b1c76492d3816e4b227c2cdd30586384495a914300da39c409982f3038a035c00c8f8524f63b1c0578f7922de3b2295acc81190a04a40938ecd1d864bc48a9c4552605450e01291529f0b0b0c708806d1ce204cc1798dd3038a035c00e8c81190a450c7ed8ec9015e044e022927a80db0b0c708801d003201b47c28ecb0736044c03c5153808a010c764930d1d493e161618e1101d6392c6e980c102aa3b3409b839d22a505560608163024a035c0aa406d9ba60b0c70880eb1c96058c09282f301ae01c403680af1f0a3b2c8a98ecd02ab13940aa518587863b428a9cdd3058638440758e4b02c6049417981c501ae4b4c93d8485008a114c7644f85815e03ac7258163024a071406b80cb1b0a00fc93d42f3858638446408c8506ea4bbc76491431d8e0e041bf8ecd1d9604dc229915305950b0e6e98c81190a0bcc76491431d8e0b0c08e83811d9a006406b837f1d960e443a08e711f0a3de47c786df190232148c28d45077240327c2c37f1d96015408e80cb01a236146a2807d230a1b1c81647418282034c16542c385e63b241c88dd3023a010401781c5003a009c3a091891f0a01b405786a50d661b7435f82c3005239c495880c71a8a4ad46c242c3803e007400c802519023214981840d05860c127c2c11d008200bc0e280191ef23e3c3718f851fad3e3e0a08e71028600a606b8107246a0424216802920913e160a093268e83321464082f31d92450c7638dd31d9a3e3c9948ec30a2a0e4408e8041005e071406b8027190232141a887410e861cf436e87690d5e1b6c8cb932b048a3e14216810d05ea11d2995cd4525bb02f405892dca653145408e8041005e0714994805d0e7a0d427c7c2f31d920e446e9811d0082041c01781c501ae00940ed82b30556465c36886d70dba3f5c9948f8f0a7e41240845329803202bc7bc813f264f39c4060932581664b72893c01f003a00640129126a2870e4400f801d00320094292840503b60aac31891430c2d0bce6e9811d008200bc0e280d7003e007400c802525de0bcc76685231d8e149420281db056618c407e842521f21b5c1d28d451fae4c4605e8eca8a4710ec08e8025067e14f48cb82b303b614541a785230e8114f621d86d10a471d341af42f3a5de0bcc6e98025073a148c7639323262214f40ed5323803a0064057807902863b0c98fc2e11d894c4628a833f023a010401781c500ba1cf41a752ef86f60ddc76685231d8d0bce6e9811d008200bc0e282f31d9a0e742918ec7067e4c4421f8ed1263e017439e92ef0a2a0d3a977c02525de076a98fc01d003202bc03c81411ce24c6e06080b31d960ef46c2531987523b3a988c33f01ae0434984c6e30ea20d7a977cdd305e614f47665233821a471e8be83628a7b0aac1ce8c850c620b4c98191d10af1148e012852503b60aac98f8f8c85e7047406b802522ca1b7c36982f31d8e14940ed82b301f90bce8b286df0da604748e391970a2a0acc0ed42cd872e4aa476341c5804a07ec02d85231c2207147618207041e3a6c769853d07220e741cb8ec91d9a3b1c1668dd326120acc17981db0a2a471a166c1c51d86083c76982071d36080475281fb004a320464282cc8a7b0714761820f1da6081c74d82011d4a07ec0128c81190a14f4166d3190599471e19f916524660d3a8a7c3630eae1b9c085512b82824ac229ec1c50a7a0aac7c6453d803a0064012801f080a374c0e28ec3041e3b4c1038e9b04023a940fd81db229e149421381f525a6071476182071d36083c76985251d8e145400e8019004a007c20282011d4a016c6408c850a5e14fc29e8ec90c2e0cfc078834f1c961d0439e874d0db60d8c8c0842d22da39c2806c2450b3d07160e28ed304123a6c01281fb201a406c0ed500d83f600940e28ed304063a940fa82091d36007400c801f080a016c02b80d71902321415982ab02020b0c8e88dd30a8203f476486d10dae1d1c8068ecd02864b4c242839522f63b1a806c5231c22016c02b92ee838b007400c8025003e10140fd8027190232148068dd3038a3b241c8930d1d4a07f474d912b0c620b0c29d9189238e15e2895d30f03b6453c8e3500d82024c420e2c01d0032009400f84050a4638440fd80f726360acc9878ecd087640347638427229e18b41828e9b00ea44ac0e2500d83f6016c02b8053261e3b34182813f1ce2403427293219d960e94767531b81ee148c708805b00ae07ec06b80fd0da24c6c763931f25de3b3298fc397190a050c981841b261e457416b91d1263b14942bc531b81ae015c07e86d70e8e) (ReplayFast.packedGroup 6 0x14c497641c79c22010400f80051d9a00a46e981c71d9210ec27d8e71069e42e4763434f800a3b3421d801f1da60e240148dd3067e148c74d8517069e1d0c3b492eb08e942e6990801f1da6001476680292172374a8b1d3131a8942e60208389038a3b3c1d58d4522d6462a23bd2eb08ed13ee7698ecd071213ea0e3ce11003e3b4c0028ecd071200a46e981c5038e0e341c58ecb1d8e42e421c8ed122c603048a18e70a2c700147668dd30082007c7698389005200bc0e280251fae1abc36b8743232e454e1a882b30a2a145c0ed8e9aa173010401790b91ce2454c76884df08e645ac3b350b9818242e28a9c041005e49dc8a1c0b7030e361227dc02f038a05bc3ab8d451d9e3b2c27d90b989ca1ad20e3ce11038e010400f8ed3000a3b341c480291ba600bc0e2801d00321b8c3738fd70ede02bc03c83bf1da210e485c912b9d960eec6c280b10e8142e61c480c109be39c423b813f0ca63b0a1dfc3b707860ab676580b71b09071e7088041003e3b4c0028ecd071200a46e9802f038a035c012810b021210e476883b707863b2c6c280b70d4a403c051825303e21482002c029003e3b4c6e9802f038a035c01280051ce2071c764838f055a3b2c0608387077e0b3470880410d4a403c36e810b021210b485c81f104a6028c0568d84a17341240a192fe877f007c76982ad1d960e1c0028e710182071c764838f0052374c01781c5077e384407581371c960b2c0538f8f9b0a00fc29ed0b91db90efe06081c501ae010493d42ad838e3b241dd80050052007c7698e711b0a02cc01f8dd30eae071476782ad07064b82156c02f1fb1071e014801f1da6374c01781c5055a3b2c1cc83bf1c2203ac09b8e4b059602bc0659167038e36121dfcdd3000a39c41568ecb0eae0e6401480d7003a00646408c850a7a02bc05c9323016601e46a281091b0a050c36f8ec30da603e415c8e9b048a0efa29ec0051ce20ab47658dd30a7a1d5e0b78741a6323512156c045038a007c769837d0052374c01780051ce203047eb86d7055a384407591811c950ab6022801f1da60df46e9802f005207140028e7101821a9436e91670d9200943d9843f1da214f40b18e4b031a361476280a304a607c4156453d808a071400f8ed306fa00a46e9802f000a3f6473845219d4a0b9c76240058052007c7698dd3005e07140368ecb0a7a3b240028ed1058706040c382c31c95027e364902c800b14f476485211c22007c769806d1d960e1c0a080291ba610fc00283951d8e0cfc1af87570dce1eca002c43f0082071400e8019256201e46a280af018e462c002809f1b0914f62908e110082007c769806d1d960e1c0a08029038a007400c838f256201e46a280af018e462c6c2900f00fa40b2290c1410a423b241c78453262a1212290c01f1da601b476580291ba6115e0758e4b005e07140c182c39b0a02dc8b381c78d923b72036c3990e8100a66e981271d86049497b401f9ba6007400f8029024a04a473882c31d9900a600f9143038e01b474d8dd3005e071406b801d003200a4766839d08ae01e497f80af018a03442168d851d964a643d98e1101d6114c7258ec901060de485c902c88af035c09b81431c223b0c15c80f90db21cbc94e8ec48053007c8a181c71ba6071406b801901f61b4436b87050e8e00a49898ec707024a548bd8351069a3b2428a801307223de43d285791d4a14bc0f59327026604fc8244029838a035c05780d125723b2a00fcdd3038e450c6a2801f08ae3b34094912b01ae03ec36b81c51f1e00a495c92951d963b1c290853c80530b2c7668129017202f40588e711d9600a46c2512b838a035c1ba839b262249ea7c7c0d7025203ec36b9143038a02bc95c92951d963b1c29083f50af9115e8a181c501ae007400c839d08363b1c22b8e11023a03ec36886dd1f1e01e497f80af085a49ec1bf8ecb0e8248d47384f8f823a07140a08f8f1ce23b241bb918688af0e748a181c501ae007400c813700f202bc22b927b06ee3b247c2c45325fd115e0758e4b00fe00641ce801d026e01e402c8125024e39c47618741018e4c0c7658d85085a114c764833f2335007e6e98c81190a007c08e8129024e38447668ec322a603b200fcd45038e374c06b801d003203ec00f80af017202f40588e711d9636141cd874100f23b34014c13307b6384436886dd01ae4a9a00fcd45038e035c6e980fb0dae1b048a181c5003e007400c8025004e3204642927b06ea00a495c837b1d963b2420284570c2e03c49378e4a88af320464286090a760dcc22b83bb1c22361403e91628053374c0e3914301ae071493d80fb0da21b7476692e306ea035c0138c81190a0ddc1bf8ec91d9646243a080ed1ce238440149235085a4c0a29ec3e50af90f6e1dd8ec885e71b6439782fe85870e7489541c79ba600bc0e280d705860b34708811d038e39c40b1816f1c96351476780f301e20bcc76683db1d9213ec29e838507023b2c1d28ec68a7b0474020802f038a3f5c37b930b035513ee06083a91d950f6e020837b08764a9c37186e71fae1dbc0d0847285e739c408e802f038a105476382f31d920ddc1d492c901823b2a179cc81190a009c8c484170c2d071e6e982c3059a384408e806d1d3600bc0e28c81190a0bcc72580f301e23b3c0e382cb015e034c76583db1d9a13ec2428417082a)) (q (ReplayFast.packedGroup 6 0x35c6408c8502161b8c36e86cb1fae4a5c8c58edd00623b246a28d851d360f14806406d81ae007c6e980191ce2042c373876f22863b4401380e701d200a476784191d9a137c239401f805e010400281c501ae01b400f87b31fae1b7c1c386d31da608741118154803f02dc6c280bd1a8a015403687010ea2035c08586df0da63b3c1d58ec7003e071c752401f800a3204642801f1d3608748068ed3078a4adc764401f800a07140da834f03923b0c28b801e869f0ae488741c7800a035c10a821102ab3b0c74d82b901f9007e1118ed2803301040e28027023e006472580f301e203946e9802f003e3b2c060802924ed01b637187b2803f006472580e51ba6035c91a811f0eae035c94c401981ae48d436f86e30da61d448968d8500323b2c036805502aa007c7634155877a4b44768406d80323b2c020811f01ae48d4371912d1b0a1b7c36981c5003e3b1c0198fd706ee0f6a00fcecf083e46046e940198082047c06b92350dc600640e280c1201613947668ecf25c200cc1bf8fd680330714013816302ca374c6a28ecf01ce03a49898ec7075200cc76580c100523f5a002c01f1ce200140728e4b02aa3b3409e806d003236140718e11225a10b497f4155803e39c400c8d85016600140718e11023e03947258041038a3b3c20f8ec700660e0429e406d803e39c400c8d85016601b4765800501c6384408f8041038a035c1c6839907263b247668ec7254e4a54371401980da3b2c0658741000a01b476580191d9a055476380e31c22007c738811f01ca392c02081c501ae02e40b281c7034a4a5437192a726163b2200cc01d003204f41cc8078838f05547638033000a038c708801f1ce2047c02081c50dea1bdc359929506ea3b3409e82ca80db01b40198ec702ab001420f8ece80db009c00280e701d200a400f8e710182038c708811f01ca392c02081c50d4a403c0368edd1b0901b600280e31c22007c738811f0082009c07380e9005203040e286a502aa3b240728e4b00da351400e8019018a071c766813d05870e3c03c41c781ae071400280e31c22007c738802701ce03a4014811f0082030435281551d921b7408584392309055600280e31c22035c00f8e71023e039472586dd201e1d340aa8ed3038a009c07380e9005201b46a280c1003a006401292a7069e3b3409e8edd1b0a031403c83951d8e0cfc1b04155804e001407380e90052007c73880c101c6384408f8041038a035c0e386a50dba05540858ec9085a4a9c766813d2601071e0028025006600c47638e9b0a4a04040ed41558722035c0e2800501ca392c0718e11003e39c401380e701d200a40368d450182047c00e8025201e1b74084930d20923e4476e80c51b0900a61ba838706f23b4c0148ec880db059401680c1023e4b32014cc81190a0dfc1c28ec702aa3b3200fc00501d2039c00e80271902321409c801f1d9600a416592b11a8a01b41c3837f070a0de47698ec71d9a3b240aac41b2312185a036c0e51c96038c70880c71b0a01fc01680af0082071481686c91d9e1acc09184191d9900a60148ecd071e3b241ce8ed3000a038c7088025069e01b409092e880db00a4766838f1d920e54763833f00660e747698375003e3b2c00280e31c22071406b82c31da210fc8a7402986ea007c765800501c6384402080e51c960714012812300523b241c8838b1da63b1c019806d08723b441df86a5201e061c6c28ec51a2e094c0f8808325763a92036c03301c638440918041038a035c08586e30dce3f5c3b791431da2137c23b4029800a038c7088375003e3b2c012843b00523b1c1cb8ed300da1d341a7836480db00a476380e31c22048c1ba8041038a462c8b14029867e038c708843b0246035c953917d25cd007e002813901c6384406b801d0032009403680d325f63b3403c8ec702460dd41cd838d1da63b2421d833f254e1b8c3a89022800b1da40aa81c701d6392c00f8ed3000a3b341c480291ba600bc0e280d7004a1d1c0b48d451d9e060c1d58d851d8e00fc7eb86af0dae1d0c8a980fc8e8f071c3b4813302aa007c76980051d9a0e240148dd3038a035c00e801924f603ec022803f00121b5c7648d850e8e031c03c838b069a3b1a3b4c155038e03ac725801f1da6001476683890052374c0e28e7102c61da476584e525791da66e981c701d6392c738816302aa007c76980051d9a0e2401481c501ae49ec022803f059b4b6c764415582aa3b2405781c7003e3b4c0028ecd071200a46e980d7003a00643b48079059a04d40998ec31ce2194c06080b309f63b2c6c28435077a3b423b4c1c7055a0554764801f1da600147668389004a0e4c763833f25521d343b49023869e0d8a3b4c0051d9a071c0aa8ec9086a3b441de8d850166148e0c28e70855b3b2c06080b71ce2060c6c24155838e03ac72580291ba6035c0aa80fb23020b347388183071a0ab20aac0af038e007c76980051d9a0e24014801d00321b6c3b781551d8e0e2c03c813502663b0c7388653261611e20aac1c701d6392c0028ecd1ba6148c73881552649148e36d876f0dae1d1c3a981c7077e3b44057801f1da600147668389005204cc165838d1d96137c81183510ab20f520e3c1c71c22007c76980051d9a0e240148dd301ae455402081c501ae10e421d8ed11d920efc93d44fb81f6409423a434f8a5e) (ReplayFast.packedGroup 6 0x25e12f8d2b00da016402a86bd0da64b1a02dc25f1a5601b41398e1b07023884703805b0286385415c91412291016e1398e1b070238841bb8e1d070638941bf8e1f06ea121402d8e1106e20bca02dc25f1a5601b41398e1b070238841c18e2500b2015402d86ff2282452428a82b9012e385436190f30e3217241404341857203fa12fc2731c360dfc1a08e1e80db09cc70d83811c420dfc70f806d028237fc12f8d2b06830ea4711406d84e6386c1c08e2106ee38741c18e2506fe387c02a805b06ea2fa45f3848507720eec1b88d6705e638440368d2b00fa40b470c86cd04b21c6413d406d8b3e0f94122806c855b1064711408d811a167a139c2ad04e50bce2ef87ca84e7387c1c282731c410b36154802a855b0e947114273882a388a135c1b72299097e0b78da31c4610647108381083e386a12dc5b90b3d08960998c0c83d741ec14e90ba839701c48b941c784e6166413541c58a1616a43d0411183a60702077c7d50d8a147a076c3390bc503a62d191a8814b08a43de4019893e060424c401381b24a12006c11d22ad0016002807700e6004c21682cd001a0dec0e58ec8801b004c00c800d1c22038c6e981c501ae02947648045086a3b44074927b26364be473840e9801a38440718dd301d6392c0b18522814b00640068e1101c6374c01780eb1c9607140528f8f014a001400c800d1c22038c6e981c501ae0eec1e18ecb1da2137c07480fb24f61b6c021876f1d4a11e410a82171d86194c76940e9801a38440718dd301d6392c0b181831ce102960068e11055a009c0028077002610b496e8d4506e616fc6408c85077636148068013001a38441df8ed1086e10bc0528ed3016639c4002801901c6374c0e280d71d3603a410a8ec30ca60ae40e340e9800a0cdc11240a5804e003470880eb1c96020c027800500ee004c21683730a5e00640718dd3005e071406b8c8318fe32046428217043a088c29d8ea51d363b0c07681b50572186407e82f30da21b5c763900f0e0a1a8438080a503d60d0494d825f04b60b6c28c86b8802700640068e1101c6374c0178005038a035c0098ec9039603a47698217043a088c0888ea51d363b0c7668043057203f436b86db1fae1dbc1df84731da2137c89540e981d23b1c077834f1d9a004c76481cb0032003470880e31ba600bc00281c501ae03ec27d86d70db6194c3b78ec308e6085475280431fae0efc76884df264103be0068e1101c6374c0758e4b02d2458a074c00d1c22045c1a7800d1c22038c1a5854900263b24077800500ee009c1c580e90bf2109a1c5c34f1d9a003470880e31ba6001410a82111d863a6c16786530572284a1a7c01302223b220e5c00d1c220014039807703963b4c1c48f851d99072e0068e110032038c6e98005038a035c10b821d04463a9474d8ec3057203f436b8701221d04460068e11000a01cc03b8f8480270034708800500e601dc6408c8500260dec1bb8ecd1d8e106c97f845501d9004e00c800d1c22038c6e980eb1c9600140888ea5042e3b4c009816302d239c47678d450752115c7654013801a38440718dd3003200140888ea504223a6c10a8ec301d6392c952800d1c22038c6e981c500321b5c36c872f0e021b443a6800502223a9410a8ec304223a6c15c82171da60d941af801303960bf62a682fe8223011417e8d850032003470880e31ba603ac72581c501ae060c73881631d9e49ec73880c10172044476542fd801a38440758e4b01063b1412e82fd014a004c36742fd808a00640068e1101c6374c0178005038a0bf41b2835f0a620cfc7698ec7043a088c74d8ec305e61ac4381834e85e702dc05882f285fb003470880eb1c96020c022801901c6374c01781c501ae1d3c3a686a30d4a0cfc05b80b11d8e0bce76583a71a8900660068e1101c6374c002807300ee04a4766811725fd0036002807300ee0034216801902460b3200cc00d000a01dc216807300320b3697f8ecc838f0bcc07e40e9a5820dca00fc0f322b100660068041000a071406b843b08723b2476883bf076e3b2c1c280191c9603946e9802f1fae1b8c084801f042a1482014c07d01d1007e761800d08723b4421d8ec9076e3b2c1c281c500820efc00c8e4b01ca374c0178fd70dc6035c98f81088033003421c8ed108763b2400283b71d960e141e18d85077e010408381c501ae3b7436486e10d6604240188e9b04360844824400d803239c400680291d8500360068ecd0246035c00f810a82ab194c23a401f8dca1cbc384800d1d9a048c00f8005038a3b1417082fd0ca63b4c10b821d0bb63a9474d81b503d614bc036cf650ae5003600c8e71003e0014039800d09ae140a006c0d700da3b0c090800502161b8c36586e50e5e1c240aa8d85020e07140e38dd31d8a0b8417d82b91d36084475291a104ba003405241c781ca066a0aac06d1d86048400c8e7101ae05fc0858e4b0dbe1b4c0aa8dd308323b3a0aac01f227a1d02088c3a91a8903a6058809280db006473880299ee6001410a8ea504363a6c0da82231da6007c0e282e700521b94384918f23420b32014c0d70221007e00c8e71000a035c765801f00b2047409081231ba63b0c76682151d4a00a47b982e7022100a600282231da6086c74d86df0e861074763851706a1007e0368027003e374c07380e9005203947258041038a)))) (q (q (q (ReplayFast.packedGroup 6 0x171c87341e9836a07a2979c22f0b760a1413652f19442052c47d52ef8c76186c22a52e9815a09ba381c40123f107a6384870303d21ecc0e4511982964462752c37108d11156150832d08aa19cc9748ea4a5db0c8c4be42418482167a8afc5cf0b9a0f6c32a45438a16457c81943698ad619342da83690a854b8e17892e2814b16cc05251578caa17342359156a5d708cc12644078b52101a87dc2f521f53a9622a8ea4a5d31f342c588b50fb54b9e1148586a1bf143c86f52b183b214ec1d58250a3ef1a9c85151a188aa3a942c585868cf319348fb45878cf20c3a2c0d2b10b02161c8d08fa4a5c7077417451298ab244a285dc5092176428a970c36b06913cfe0af8f3ea5bb01240238190a5b70cc48d852d385064ae2968c2f521e1437e20490dea56f0cb41508499093e12bc0a392b70d054b360f287350e420ba2965c7e10d0d4b262a8863b0f321e4480882df0cad437626b80ad259106a63e987cd20263f3c86e41a7834e01440d452c78faa1f4c3cd8791258d4b261b88f38a58f452416f9010a58b1544960c6cf201240ca95ec1c7042e41a2846d08d0f8114862d58520a57308bc8e251b98ab246e43a452b79ec60c5a95ac1e520214ac632f87b520261f7c3e99122a553134c2624f518c6a1dca69bc7af1ea234da046c08d02c14a9e1979200a26b0cbc2d9822922694a962cc824ca247448c7d252a186aa0d2294ec54d0e214a662d785369f2f3e5c33a529784520c5259bc559166d47ae10591ea880f15448a484070b9d3c962b98f24a52b06ec30b52858c96185a940c4af21c149de01c803705ad490626790da897b041c25e51ff828e3d5a8dfc3710c9a16fc8df51f786e246fa8f2c35d07a1477e2b490f4a397079429b46618b720f942f145eb8cc217aa8e1d00f014546de0569036a36316cc7da51a38b56168c75251a1a36e1f328cdc66b2315464605681988bef1cd48c845eb8bd617dc8098fed23231f848f045eb8b1e17aa8c7c09d04c9462e2dd8f7aa31300ec01a9182a30f0f941d851858a9a2d128c1c3e5075d45fe82c810aa2f7136c86d4d2f82ea34ba1b7c36f237d44e689c810aa2ef192c2e29176a2f3136c29e517789b21a3a8b9c03b007214b28b5c63b14b143be28590eea2c715242f1515987c6141a8aac4c722a9455e1e98506a2ab0f8c7e95153809601342a350e98b5243a28a7c7d30ce945362a490cd159d40462d485510c6e14d20d2d0110349452e56590cd140145262a886370cad450e4c990f51335443e285910ea28312fc24e513f8c6e14ca89cc0150dc544be2da85e2a25b12442c88312a257021c0b051298e92470c2e651279f9e124288cc4910b1a404a887c64320254306083846884c31c343cf82610b9e077486041c1855207022a2c5bd0c9215120e0c2310381439601c803504a118be31790e4a1ef37946a8816f1d0143ce0ba8e80a1e3079482e50e98aa2173a5afcb7516be15345b550b98ab22dba85acdd51c9e05a46a342c183860b02694c17102e634a2856c63b1221427e2d085590e92422e8e185cea11315240e1852886df01341b7802aa10b479432b50738aa22d6a835c049008e0662831d0b50af6149a82ec6370b52154429a90730cad412626380ad032d3f4e2e38fd2a04b08e419050238ab218742d08f73240209dc3f190f70491402e2fc91ca9fd308c484f4f9b814e0f2a7c7c5a50c421472207c40f093107060e881c09f0b156489492009ee716ac2d092010ab246c276ec54d20653b4e2dd822f050a09b416c82489da318942ac8e249d9b093c897824c8eef19842d98229065e164c39b8777062e17d42484ecba3be173a764c5591d8d1e262d0854b0f12392a763c3311c4a44449004ea5a10a3ed2739d1a91fd643c2725c54b2065389617a863b0cad388628592ca9c3b049495e4e1b89ae44626ffc62d20c51f1630a87c48a43168c2904da3840e4a826c2c045252d0d1e02683468a471904291425f8712097a6bbd1ff23ed359e08f91869a57088c8bf4c85873a45da641c645234517ae2c385ea990312ac8444c7f8c5a3fa23e1c02f0f850d060938340844b01241124c0d816e3b725f3c0b7205923561c192b68fdb07f494047e7824a460a3e5c0b122711eee10191908f6718dc83544378c9210da1dfc21d077d140e0a085028f63040489347a184364b123cac21d22951e3e111930e8ed3085c986475783fa443a3a4c5a10fd91d1e05b8e728e8b030c6bb47418c5a4172388c63d0f751c1608e87b28dff18f43d846cf8cca1e52361c0370f1d1ae605a827f24821c4230cc2e511a914f632491788a7718bc85641b7836e3e6a292c5c71f55148e19687e70fb51486847908a859b0aac1664519850a43a227dcfed0fb219d223bc14b091d11d624784579ea21a1a22ac57f0b0a44d221bc4d922f1106e54c8adf0656277a14cc21f05310f6e1c280c30d490d3e1c1851706a21d241a743bf872e4c721c5c04102461aca1a7c2030a2e44fa179c4d708c10ab62dc85e284e7171c1e6425f841e04bc359409780661d14359800980120d32036c59907a1016e1398e1b070238841bf8e1f0a0209cc70d83811c42016c1568da280b701b41398e1b06ee38741c18e2506fe387c02c805500b600e410e80970de60bcc7bc80d304bd0bce03682731c360e04710805900aa050412fc1a31bfd) (ReplayFast.packedGroup 6 0xcb47a584a7028e4adc0528311044e1614472883510720c8c811852913be0a4c12682490136070c0ea851d068615342da89d885d74bdc24c814d0c524bec4e840df8a92178c1e9863b0fc21c8415f87e50d520ffc27584e705d6067c0d0846d01be45fa1ffc5490ca60ffc2f14581964211d44a9451f965a11d44b0449b89ba1a7a24cc2a10c760cb431481e9029a4bdc24d851f0b023d9c24c459391ca11d44de45818fc21e4430f91d71c49126e97b851f093605343148f670a53100c986897c8a3f05340f48629065a18ec9008fb51fe24b6c4ef903f096a15a487a89ae8937187c17a814d03d218a4196863b05421f84390879105d2389432c820308da17dc49788e523fe029224cca2108ea23ea1fdd0f515d50bde7f892db096626f20a6c2f7094e053217bc2a1065a18ec30d814d0b020fdc24d82f725de0c9c0f483fb1ece14a41498fe90a3e126496d80a50fc61f843ef87e501c21e6c39086a70d520afc8518805126a053c2598f3707fa24a40f18593206625342da86788933236424c88dc8a3f3fa487286310b7608bc8228249049a075404d809907560ea42f185490caa11ac3d884270056040c7bc834887f70c94193832d21d623bc25982f91fe216943f188f30f363d9480d85490ad223d47b8903325e623420a6c14d08060fec17b92ef064e186c0f4867d0c7640ac7b392b7095e089c2c282291fe249cc3f186c50a3e0a4c124824d0386075404d85c111ba1fbc28e83430a9a47a22e0c2932629147e335894f11c20a0c12481c30a3a48b42a68f7b0b8222ca0a6c3fb05ee4bbc193861b03d20cb431d8f670a520a4c0a689350b4a147c46c92db0fc61b143cd8edd126e16d41f285e3075a15248f7451f9ece24d43ff82931fd2439419685bb045e092412681c303aa026c04c840506861e347a28ff11f8e12d449b90dd12490d0e318851d0a3e15241a585e308520fcc981414d852643947b3863125de0c9c30d81e9065a18ec15090c5029e05342598f3705f23fc48489099093616943f187e107ee0ff4404880510161e6c390834311ba078c2c98655206611ac4a6842508423ca42b6810106a608b404d91b48b27194c27484e701820e1c39943438686414c0c38f268a5324e44a784998b4a0be21fdd2ef064a0c9c30d81e9065a18ec15083fb11de16041fb92b70932161494043fba5de0c94193861b065a18ec25982f92122126c2d283f707f623ca24dc7c10f7e1a9c7a2912287ff0f4c27343fb8c5a406c1ad8549210e10821a1c29325e64b8c19d42f98966438217bc61b065a14820f4c6290cfa164c2e481e90d3d0b060919026857f010c02082ee845743348ec91c483d30cb42c988db03d2164c314822b103a206c15f88fb05823d9c4a942c1865a48043f087910fc61b1431d82a10cca142430e8f731f0a1ea43a491bb2026030c17c82f707020fe435a42bf865a48043f087910c3e3b4471291d712a508b63188421084a0d64981422b865a18a40a582a124021f7c7b080a5062e1644115822d0b0a3f043f087910fc61e7c3cd85ab092234dc1fb85e707fe0ff497b863b106e20cc4d786a108f647e44ec9011229215440f082f922bd07a6196859311b6164c0f4832d0c5218ec15082bf028e0b04318866506863d9c5904343a4021f8c36287e109561eda160c403094612fc24d42bf8b2607a419692010fbe3d843f087910fc61b14314863b0542199405283170b1e08b41158f41112e22544de92d3164218747b98f850f521d248dd901301860be417b834307021ad41ed83fb0d4107a63148b3d0c3e0cb490087e10e420a8431d82f505d20bac3c88ed10e3a389432c85490aca11ac0f4893d12a6100c251862d084a14a407b82c083d31f843c886590e3a0c8c89a82bd0bd60afc0f4843325f12cf6314931291b7186c2904593967a4bbc19388db128a236c59e92ef064e186c31d90eb0b2645544704593a5f624e47b3894f0a1216942c948db967a4c6434e863b0c364bbc192832711e23d9c4a085090b4a164c97b88da8b270a8433292db014a1f8c2c987e0a6332cf434e92ef064e24cc14992fb11b608bc98ac2490cd64bcc8c5850f1ee14bee05292b9828e3d2a59ec629167a2d2c3148f41165a25840a580a525ee277a381c47b09861c0a59ec629167a1a744a48629029602948c2d2f7138d164e80984890b252cf631d832d0c521a7458c92fb0fc21c743f1879b05260a844a49185167a4c544e3822f2572092451481c305ea187c19182bca62b0a8489a8323145243342a4856920662d128c2c63b065a18a434e8b1925f61f8c3628293080618747a584a7028e4adc05282270b0a271c124919b0386143c8c2851ca61b4c3405252fb8cd63f1c96d8b4525f6271a640cc8120554c4e7a08a20a5f7143c8ce47b78f221eda2c9c6650b6608a42c947b78a1218743db9310a3f3135c8fc51398c3e38922fbc7e10f221c8438e832d0c760a8417a861f064617dc15f82e905d644d497d82bc83c718ec17482eb0cb2078c0919138a227444c8df473385f20bdc7ec4475829612cc3998474a6231d248dd834b08d610828ddc61d237517de196863b05420bd430f83230cb21e442fb530d828e44c2985c395085111d618b858b0b2211d2981c10300f14c061a58428a5ff08bc12452fb88da07a497cc6e50e094bde05692f58506)) (q (ReplayFast.packedGroup 6 0x1f462c587d11ece2cea3e8c62111422b1433284d522f62bcc53f863307f20a8485d45f78a1e14342bc452396a216ac2918a7e8b17162c2d28b3b1ece289c45188a1158a0c9414f858b0b4a2cec8438b4916a244d431e85f71685162e4508ac5156a2d444508ac514022d444508ac50fa2162c53f87db1fda1f6433b47d196a240a43e68f450fa23ed2340c681211e17a4899508f9f6a1794340508796a229fc2d585a311422b1419686411f6a1f7c3539029928e22848d98ac49fc322845629029169e2ad47f0503187fa29fa7f0cfe1169240a45a785a323b940a63498b5111422b14500869316a23f845a487e50fa23eda813c5a30ce5408e32091e09fc31a645a7869516a21f9439c88a1158a29fc1508641065a2ad48f045c5845e17127d5c63104d607c410a82d087db0fe425b83ec96ab051c79d48a1914218a45a745c58b8a3eaa450c94714fe22845a890a1144e0ca431186750f9a3d147e588a3a5ee2712450d0a1144e0a7419486230cbe228c45092a9162e19d43e98b550c961924579922316853ef67a6860916a93e16043802a9ef7169488647d18c8229fa39dc5f50bda0cbc39d87d09e7b19cc7f583148b0f0c9c2c34f379fd63a72794c1c3106d1f7631c87dc90671694419851a9dbb0cd41674ed18b7e0dc415f818907a11ece3ea87d30f361e4494e82df0f651c9e8c687271efd3a962a691e69c4b079475e4c818f22421a63fc5b907912d8e55d8b6181be29d259ecadf01be2a621eec12d01820f72590c36b07912b6e06f890e95b342fc1724ad78c6a3d4488891ba95ab052c2598fbc95830cbc3424ab5864e251a554c98d065a267a528c7010e5928be177835d218128061968a7e933716ac342494f81b6049493c44558c8211524a6c3310a4120162dd88049237168c43585511f9209547dc486f86d611a2436c6370b461544901486b8b4640448d68fa490d3136c3474457896e115c3d7477b8aa2152c5b145a78416429a252c5c30791128e1c78372890f0a4c12642ad87364b92144c2ad0512253a220c4b50c7e1dca144c4411e8a0ab41448aa90d261a6456b8adb15aa18d425a877288830ab41448aa90f7e12b431586930d322b5c5008adb15aa18d423691bb0c3e2b2c8eb8654855b2b641568ac105122aa4220846d15ad110656c82ad1582110456d8289155218fc25a886d10d2121c27384e907a6030425187bf0f9a428c56b861b0caa196433a8549070e083c095914b06523f62251cad9055a2b042208adb05122aa431f84b51f9e3d1433f85890b661e9c4cd877b1569121e2d3909888832b6424385a30881121e5288ad70c360a245548639055a2b042368fa50fa61e4432a86590a920bd434a8ad52376452a220c69515a90ab6156869715b5100e20184a4855b0ab47a08ab4855b0a2455484b707f20ab4565862107db18fc84842ad85122aa48fa84a3156a0fe425b90a515ad0a2626b862915b20a2456a84d5090e2b6c5608ad714a219042d1861b20563e9455a87cd09663d143b942898882294432085b9051221ac437891b0fbe3f2c33f899b015a253414692bd20d2071c15681ed07da28bc56084b31569246e3148ad90d4e246c85190bd15963d9c500448795aa121c56c494f8d362b02243c5a3090e45544cd45a78c362b5a243cad915ae135456d84871f962942243c61b211d0a261448ad50b5616b456d917713350a26144899b0b66110634a8ada8513169c435886f015a253c1448487156a19ac3bd9215145e08dc2209068890f253c2438b2100430084012816096430a2405685a703ea08bc13a4289815a169c14490e6945f02b426b8a3506d63ce24a7c5a710d621bc4a6c4d7015a0a3413881c7033606f411d8f3d00d924be0fe925c91b71b84383917091a30e5401d804701920a62459c7b30a9a42523d1c1391f011bae1f283ac82a31e8c8194015802a1bac0a8489784723f8244ac549106f3e3c419d0292145207620192ac903705bc87948058cd6167a3dbc4b31e6d1ea663f862d19011e8633590de8f1b18f494c477b89a23f4a0ddc1bb0f411dd67bc8079008e0f2a399c043233107ae31181ea8cf30a0c97f45f78ad2406a2f5c54d16c117061fe90092569164e15092cd07f9163e3ba877b20263fb42c783148b030f941e4455f837a07e2294c5510a9a28ba28fc1d5049112667f583fc88eb0cac4bf43ff8ab225521fec2a120610fee26091588687142488f91ba85ef036489b42eb84520c3a15fc64d1d4907a65a584b31659078e2a483d30bc505362dc83cc81c316ac2e640df829a07a4314832d0c760a84332849925ee0bac17b85930b021f8c3f085090c3a1e6c3c890131dba0fdc06f865508d611b40708475164e47e457540e187ee256c8fc892e81bf0a8431d832d0c5207a40a692f705d6164c24c858105ee1f8c3cd8edd0cca187428487e12026156428f829301c211d406f8b2681c30a8431d832d0c5207a40a682eb093216042ac851f05264bdc17b87e10e420afc2c987e30f363b74332861d0a12404c05280e10fca1aa43c8881b127a256c259814f07fa0fe42da83ff03c5037e2da88950a9215842af80df096a0fea175d2f7029a07a4314832d0c7619ac1758fb51fe24b6c2d3903f096a143c88989ae85d7199415087e105d6187431d850920260fdc3ef8f610fc61b1497b814d0c52) (ReplayFast.packedGroup 6 0x9bc17586130bd63cdc8328ff79fba291c504832711f93f767ee832906462b9a7eec969064a248a79bc9e712fe0ca4473426f85d6217430985fd05a209bc5ba4ea397c62ff42988bee98d716542cd92e896eb143c2fe885d0c260b447b881c30b2a166c31481d5107a49a419092e916e1225644a85e296e3279c4d1832711cd20f6314850d0a1e09dc141829313a6279c4f090870b4a2dd45b8426f8a1e3dc42ca859b008e20f4141826e979348846144b71a1163e3a519cc99185e05c493a920917890bae287851304a607e451982eb0a1e0a245adc59b0c260c622f5c50f0a1a1a642f5857319a10bae5ad862905d52d6e287851304a607e4519c1e518d50bae150850f0a1a2d6c5b98a331e6e0baa519c50f064e257242ec50d0a1e35fc83a90c516e23a8c1958cab18d62174181813b242228cc5e482bb18ad3a8e83a8595066a166c6bf826d13b7143428789db13a615344f24b71a0ea184c2cd83190a1a143c56982890a9a2b9242ed0c50c26166c18c8595066a35fc136850f16e2430465590750bd6143c2ca83350b3635fc136861306322dc486281e5214e21747fb85e30d322dcc1928a3b1fba0fac75150c5a0ea14342878a8d152a153454f50c18656429a5b8d0750b2a0cd42cd8d7f04da143428789db13a615345b850a7851207944d150758c26166c18c8595066a35fc13683371fee143c63d8cc1192e313c668885d04aa268c4c8883b06120b9c6128bfd01d63eec043907511cd421e286850f13b627842a589d296e32dc454f81e513c92d0e8438c3a8bd72d0c286850f099e17ac5b650a5a14a0e241c38cf0a14b4474683509586fa0dec683508f99fa14c46385087985214c462740ef8b4a188407790a2a0f70e0c1c48cd89aff143c2898d7ea04b334c28b8c5a917340c481242958b3649cc2ca8079052a178c751824890bb217445c81e5107941d60b98b9ea0e7190c627503182ae056c7dd447588ea2822814caa113f20c9452c4ff78a1e088c28685730af23f1c03a839d060a18442fe842705923f727f8c39d1fc308842fb4fdd8b360a4c1244fc78a1a143c11183970af13efe6138c2f056a30c2784c39d0bed3b4610981f280e301c403785f69d4700e42cd824d03aa034403c4d4d8a1e1444229837296ef314428b8c6c8c8748dc61345358c8614d25bac5ad0b52276a5b4c0ab079d2d96062807896bb0a7c19282bc96a349146864b4f842e07ca5a4c5a90c423ee25a1c50f168615642a58b7096871434287907316c92cee627928b18552cae62f851719b52c5e075928e960b18dc30e854d20ea14d2579cbb919a2097463d4add856e0ae47514ac5873617da519ca451466153451d4ab592ce25542a6895c952f18c493b90e294ff02e4092816f034528f61cc8ff68f1b3f947df878c90c30fe478447bd8f7a218c51e804d008e2182436c61b10d9218628083ca8f7b28f43de902b10c11ef651e804d008e29fc25987bd10f929fe51e804d008e11ac1e583d307a2139c2e185bf0f0221f48f68288947b135c2798a2f80ca01842424a018b7201340238fdc93bb16f43249152938b0e3c1cc83c8881f103c51a849c92bf0ca481348bd80724b3a45dc2a723e5228e024804d08d11dde31e81e51f960cc43f187e10f361c84517878c8e23135c0ca42c3809a0b0a2f8c3a7068a0f322c9c35325c1133e2678add0b262cac45e88bb0be2131229bcefd1aae05d46f744cf8c52133c29b45f18b26134459545378936228a267c4cf028e17c2267c5931656133c26a85368ce3102476845378b864bdc4ee8229152e0cac86886cf0e6e1c343cd85370a7a2da229bc5b103ca099429b809d23c917c62c98b2b0be2128430392408be3164c2678b2a8b2719c43498b750be22b742c987790fae257c85e90a1147917c62c987790fae257c19387768b2719c445185f10962164a2f8c71115ba2d542f886708e2319c4451895f029613549138b048ce3257c4518b770ce22b743888ad514011c463388add11462ddc25987790fca3fc454b4671940227145bb88a309661c445aa8670938b2ddc4e289dd06622a5a4e2c9c516ee2a5c86990bf147a228c25990cf140318a45ba49c5828e3f524a3c29d07f2443a451c30d1146257a340c5b30d01228e4e289471e822cac5008add02960c9c451832d152d289e876907a9147280456e92f713ba08a445183129403280411c88bd11763f54832823d02ae056c0158fb3098e171c056852507a20a1c1b68f46940327144a3895f13ba2a5c7e587df0d4e428c85e8b5d1ece28f24e2c69716ed251e34d8b7491473fac3bbc7770ce9228619486ac8fb705bc6a647bd8b860f423bbc623147a18847b38b5c8e231e1c54b45f1891a0fe42c9c4d51609148e7e38fbf0e210c361868b170a4612a45a7458b871a0dca291c8a3128e228456283270a46164c33b45238b16168c29145938f9a22d481845238d2a2d2227dc6450b250c3627d8b4f061a1a645a4430d8eee2d442d588a1158a148c186894702961ef453f430d8eee2d444508ac50b0a164418685f08a47228456285230452228a291c8a1158a1ddc29147d181560f423bbc4fb0d262d3a27dc8a1158a1f4451383250c460a7c4a3814b09f63f843bc88a1158a0c542c28591045217c424889c516a20fe48bb8af28be33f843bc88a1158a12442f887771145))) (q (q (ReplayFast.packedGroup 6 0x316415c87f285fb03dc309850f0bfa3dc416a427586ea0e141bc8a7f19b1073613a8c1301b604fc64e8127039a0acc07c86d90e5e03dc30985fd05aa143c7b88c6d24c6330a0e6c57718b209d460980db027e327409384f101f21b6439786d70e020d0428781cd0eae31b447a82fd1956338217ec13f193a049c17e457784ea304c06d813f193a049c27880f90db21cbc07b850d10ba0b646438c6d0e0e3dfa278c13f04fe327213ac13f193a09d413fc2b7195d09d613a8c3704fe2e4c278813f193a049c2bb8baf1986094c632457784ea05fc61b44f181760d1e19c8c8684eb04fc64e812701ee09d405f80b90166321c5c98baf10ba00d402383bd162e314c66e8bed19320bda13ac13f193a049c13a81a28683143428781fb041e082c6708c870bbe0e6c2bb4275827e327437a86f70e2e09d462c834705660d021a3c13f193a03dc42e8c870416049c017850d24520b646708c6d22ce09ec669825707762eba1a0c13f193a1bcc369812701fd09d637986d3068104fe2878275027e321c19b8c37024a0d1c36486f509e23dd467046c9817e068a278c13f190e083419b8c37017e0494112802f0dc21acc5ba9074827f04fc278834784ea05bc5c9827f8752336a09fc13f04fe1b4c1a38b93006a021c1238c59195e0aec1998c37024a03e406b80d91f7601245f6434784fe1af43648347175e01f40494347868e04fc13f86d3066630dc09280f901b206245f646c9817213c21a3c2b32422316415d8cae827f0d1c61b827f0d7a304c09f8b9302d21b241998c868d9302ec937413f982604fc36442258086418209fc13f195e036c13f86d302d603e415982bb2422316209fc13f04ea034401a827f0dfa04a408e8cd917da0e647c1822518da086c38950619afe31b2364cc37068f304c13f86d3230109d613f86fd005e33541a38d7f18da3e3c13a8c87066e30dc0928cc303fe010c12a907b20c109d613a84f087170e2c3644275a10e2ebc8538b9300fa09fc37e8d7f18da3e3c35e8274a14f091c62c8d7f18da09fc37e90a6a10f35fc636827f0dfa3e3c8438712a14f1fb46575087808e09fc35e80392422091c1598b93195e05d48a3926f023a304c58b8bec9f1f335406180bd190e2e4c1238713995e1fb462c434786ea1c4a13fcd7f0dbe00bc636804304fe2fb408e8f8f20ea1abc1a3908719a90d1e636827f17da1b7c83a83470e9e0e641c6839b19b2334c670843b0a620d92843c0c30182321c278c333186d0d1e636827f17da1b7c30286130c16143c2fe84f119b248bc1a38cd3210e4592278cc6d04fe2fb436f8143214e10b464c8cdd09e21212853c0d9023a0434843c2e7198541d65f6850f0a220dd43898ac519c20df46698373085a1c12562c22315891c4e286850f0e2509fe13f8cc28e274b0c92f427f98da09fc12a8335190d09fe6368713066a321c0ff907519aa030c13f907b8a1a143c2e485cb0ae6338283acc6d066a321c0ff8043005e143c7ba8ce116ea41d435780bf1fb141d60928fd9866e30da7c7c1ff0406321c41e8ce0993310b42878511087210fc66c84a319a5325e02182030d5d31965d781e70be6456c07c4be3867230da46dc0a311b61b225bac37520f60df453fcd4d19a5217630985fd05a649b241ec50d0a1e49fa383c2df198509d665781730125079e2ca859b03ce09d47fc827083cf2ebc661825300fa02c442e86c90e0e0044287851303f231b441e8bed01ba03641738c13179a079c10081fd193a1b0c62c483d975e330c129807d0162217480786f10d921c1c06b8091009220f4609904b01b600dc5e6483d8092330c3028595031605f466e868f186e09b441e803714fe2f3241ec50f0a2607e46368011242a20f4196861913b705cc657483d83ce261402b84b30355094e287851304a6097441e485d8a1e144c05092bb04a620f60fc8c6c8f5732a463182b519811e262a6854b099d09be0b18fd884db09b43d5826f10ba184c28785131e9a4bdc0fc847513b6268c8538c6705c22f8c41e878918a20ad463449db84de1eac97b832b13b609b43098f4d08ea18a44f383250a1a2dd474e87d30f2244e44f249dba5ee276a5bacad30656274a5b8c5950b36011c025827484db09b4287851303f2166c137844d0f562dc416f82e117c6325c0248789107a2dd4634483d98ca09bc42e8259174a060c19d4789838618a43d5826f0a1a143c149883d06562b9c1448ad315c218843c44b718a1e09b428981f910ba319c2cd826f089a1eac860862916e2326264bc5fd10ba184c168426d90ba16542cd86130a1e17f4141826d1ee20b425adcca905be31ea3d5c629192e1eac1498a9a8f57325c5ad850f152a41d44c885b10a1a2a3455085a504ee217430985fd0a96173c3d687ab0e961a9c7c78e9d03860b4481450758506325e2878a950a1a2a3454f854d210e41d464b826f0b2a166c1368c7b04aa2642843cf71211541d6286850f20ea499455050758a92421a2f5c50f0a1a15ca137c50d04de2a342f58aa10a1e2a5454f854d20ea49fc843d0872117166c12450878a1a3ca454650758a1e09bc54a850d151a15346684ff98a1e144c10981f4917322e40258ff897932f246174ff98b2a166c7fc88b98c2622e279bc0370a26144404580e5005532ae2878513042e07d2137c26f19550bae37881a284df) (ReplayFast.packedGroup 6 0x13bc0058cdc84a718143088049009a11920fec0dd0215027e02390d8800f027c268800683cf096435c4149827a0e642424007813e16542cd81e71986001c61b8339030a0cdc0c38bed193a2ebc138825305c22632003ccdb000e0524286850f07522e4c34a857319c2276c90f414985b233640a48cd503ce1434287830d099e15cc2728ce1186e172c1a341e7800e143428781e70d2a15ca0f3c00719c20b6466c8653193a079c34a921f19b60cdc12f8c3683cf338416c8cd9000e335434a8653193a04fc2728fd882931a54003413f8a1a143c91c400786ea027c0038bcd0b36184c66d813f083233641f28cd50292139461b8337195e330c18c8c9d030206146098bed06120b8447f414983ce04fc34c850d0a1e25044a1851b129218742d288b2827f336c27881e7027e027c0038bcd0b2a166c309850d0a1e106466c83e519aa0e140fe846d08e2139461b927f030206146438337195e0c840c38c13198609c45f680c3193a0c245d7814904b20b8441280410416416a0fec007179a336c20c8cd907ca33541c283af09e2172409f850d0a1e146c64e92c300ca0e449048c13029607f45d780b7181a3d3c1ef41fd800e2f349048037010a07f42bbc0e31f75146e0038bcd19b6106466c83e519aa0e1427885c9107a321c061820b07be38ec3af44f199b6001c5e6841919c2079c2ca8cd90ca632741f283350bc5079e1ba830d013e001c5e68cdb083233641f28cd5070a13942788c370bba04e419b85d9190e32746618185025e2fb40f382e110ad13c62ca83d309ca2f8c2f143758c521a7a17ec30905ce23fa16cc007179a106466d41fd99a611ac30286110b36184c5f6846508760c8455241e799aa027c10580c303fa2ebc16c81e7008a0f0c66942d9800e2f3401b802d24c22e4c914808502023eea0feccd50186082c2ca809d007e079c93088bd0799079e0038bcd0d623e6439782ff19560acc63691db24cd04fe0038bcd19b6106466c813f03fa30dc0f384e519aa097e1d489db172508962ed857283cf18a4286850f16222c4c58c86210b4a079c85141fd813e06140c38baf19862fb42ca859b06720cdc6438271193a09641708984827f18a449e850d126a1694310850f126e428c3ea86c50a36153449d409f813e336a086c2e123d5027e086809f07522e4a04fc007179a1064048809f19ba166c66c84e1186e0ce412640ef808e3cda04fc13f0c22181466e810d01de117c1dd8baf007e228c0038bcd006e118c0718fbb00f60d9c8ed813119b20ea41f39037172601e401680b1013e1434287857319c2097c1808c9c81df336428681cd19a610d4577862915ea0ea40fe81c301dd07f62cd824e83cf1f54362851b0a9a0c320e6c50f0a22162a09fc00708322f32086c10d19aa33740038bcd09be0732086c007179a07f461b8cd50c0a184409f8c1301ca106466c8385021a08945f68463058221fc13f8f3703ce2e4a112c007179a00dc2ca8049162e0f3a09fc007179a335466e8037028e106466c8225027e1d9c80786dd05fa2fb402480e305b23eec042807b17ce2eba17ec0dd1932042a16cc0370092038c0c1904a844b001c5e6859b024604bc5f68c9d24a6093c0038bcd01c600dc0248fbb0b2a02141e741fd800e2f340fe812d039907f666a80c1000e2f340d586f50ed604fc0e6c41919b104fe66a8cdd000e2f341c28473193204340718bec821b33740038bcd006e165464c8bed00922da47dd400b8182001c5e6850d08323364096838503561bd4395876b021a0acc0058c9d044a494c62c92610d6611cc0fe8209086a31b467087a519a504360038bcd23b62fb464c8472801704b42878513001607ec10081f518d9002e17d82ff0ca63384655870718d9001e09f8c9d024e043400381cd190e0bf45c9803509e20b6461b9247017e021c66d83a919aa002c66e84e3198606ac90986f51f761cac07582fb05c22fb2005c10d000e0b6492382fd172630dc66d83a9039a321c05f813f193a13c4093818b17da036400580fc85b30bf45c98035039a03dc2ca86110b36184c28785130a220dd402582d903f209c4042818322290dd60e68c87027e327466184f101ee184c2fe8c6d18d6095416f82d312d50bf6086800702ea32ba16cc5950b36143c289817f04e207e213ac4ff186d073619c810d000e30dc0b88cae821b04fc64e80f70416081c643885d18b1001e0e68cd5027e3274093800717da036427880f90dae002c3808576801703640208cd5027e3274093802f0a1e144436886d70dba3f5c1ba925f06f2334c1b9842d021a0b8c6558c6c800f073466a813f193a049c017827505fa1b5c3648007175e00fc35786fd0016316415c928301f109fe2898511006a3e12005c1cd19aa1b240178275027e32740938007175e00fc35786bd05fa1b5c02485130a2200e413f82b301f2035c00580db0056304c0438093172509fe09f80f710ba321c01f8c9d024e00bc28682d9245231b49128ce0800f0bf436b8049027e3274093800718b200e458b8c1301b609fc07c400785fa1b5c0e68cd50d9209d409f8c9d024e00bc15c80f9000e004480046c9818603045f18c8685fb073466a870105fa15de06180b71f1e321c5d78c6d0683084c0f9c26703e50bf601781cd19aa09d409f8c9d024e3f5c0218c6d027e327428682fd05b2)) (q (ReplayFast.packedGroup 6 0x11c065875902361cac448c2231fb51d667ca808e842b18442fe888d084a08845cc808f017222cc35e8891005a341c10a875f18ea1d6464b48b3812600a403f8bb501de306a3acc59b0e56494c1274215911a08845cc88910ebe341c6738045011e02e401680070c2217f4212803b009622cc5da80cb01de0d0460d8c8f00fe083404987590d7e476c10a822c916702e4016850f0a2600a435f81f5042b07ec10a872b22cd22461dd87cb1769223611083b090af2e6c0b98cba90672e1c9298b8c8443023c00383a7044217ae0608cf48443001c2f583a719ea20cc047927d044242949159194906717ac3f5c7eb011d20b660e816317ad1fae5eb87e982e232ea2f5c007074e16542f580ef2412158602683cc8aaf00f428685610a9a155c3f4805c8ac300f4286850f11521fac2b0805c8bd7023c2f58007074e0884852808f245620b40968d00905b001c1d3808f232a33d22bbc0490aed1be612382d08bd71be460e4221800e023c1d3922b0a1e340409682210f9210b467a82d9870a0f5c7fe8472844333a46808007072e0b6404783a7245617ac2fb837b008a04b403181fb043a08849048c05180200c475945eb9a02023c00383a7245617ac37cc167197517ae1bd8045011e04b40038397074e17ac2fb81fb043a20b462e45eb86f6023c09685eb0b921be41ef482d8062407a3d2c0bf01722e2a3acc7590d5e1af40498b9a8ebf4254673838919dd1d66096811f17e91cce022804318dd1cae09687138256328a1a3c031005a2e1a0d2c1a51a2d0b4e0608bb2844b00bc0188bc083e7341c9498cee811f001c0f98225011e0d1c01d8713083a0ce416947138c0a18442878019030605fc0c384630f92162c19b86130b360c64389892d15d22ab40a58c1c8e2748ec68646b9983630943298c0689ef240406f8912868f07cc0478007067200ec20f82d38b361b2c126408f844a07cc047800709ee2edc20a83a5176a2e845dc85950c2617f419c833717560b4c2f18ba9056e28da112c08f000e089427b83468583037416044f7883e2eda1a3c007011e08941a383971fc22e9c7e38ba90a1a15242ca86110b3617f421284ad175a09c45a78ba504aa0b7c4c785d913110d1e20a8bb6844b001c0f9803b041208941a384150d960ec21a3c00703e608242ca81870d720f22112c0c7008e0e5c7f0859b02723f6c10e824884131434287822483e7023c0038ba303e60e5c7f08fc7068e001c0478ba3041207cc1cb85f7185e30ac1058c3f01862ef4093802f0a220e5c023803b0a26085c10e8c29184e483402184f7188610541d880850056035c07e86d70db23f5c6d18f8905c635345ef44f7808630ac0618bbd005e0e1449741f3868e07cc104c41f188d07ce6278c3f070e2ef427b8b85017a1c4c0f98127025230bc4688c4283e707cc61383411852010c6278209006200ec35786d30e5644f45ff472b868230a402385130a22022c58b802b17be035c399871785ce30d2389c4f703e6166c1254707986a309c1a08c2901ae2ef45ef82e7231a30c437d87ec83e7311c62781f3185e0d1c20a8c430ca61c1c20f885c8e0f165459d85e3099d07ce6278347187e086c908925305662ef43838c430252311c1d5802f18620e1c2cd8b85049a02f40ba9147192e07cc6144707808e00ec1ca841502862d941d846fd84463e42365c5130a22011c042802b0c22184c0c1817f01e904fe09f830c8d731814308850f0f92060c23145df8b4244a228dc8e901be23aa17bc7fb1032037c3fa4275823a0bda047c08f04e913de1d58c4684eb001c13a850d0a1e0f941d387cb0ae6487c5cf4275800e02742ca83cd0b2a143c365425f8a1a143c2ef8f5c811f001c12f808f17fe311c20f8bbd02d630c2047c25f013a001c2ca8275011e0e941c583cc893f127c0b58169171d127e5bf816d178d0e2e1d2803b0b2a1844309850f009a1f2482583cf083e116407a408f813a165404783cd01a60e2c0a086b88717307404e8595011e0f341c980d3230e0f4427b81850e0e136c136859b0c260c8426b8611093e00ec041851b00f207ec6748b9b1a022fdc01680b125ae0dec1c5451b8a1a018c28d862b0dfa052c42f886310f2219c31087b68dfb2dc490c804b00c6143428786fc8e0f166c30983210c22127c01d86050c16143428785fd083a413c031804b24322dc43de8c1d02961bf6449882d111a22442a58af2811f166c047803b0c0a1844309860b0a1e144c2fe804d0f92412c08b8e1b083a413a13ac09d000e165428783a704ea1b2e3e484d7079d1b268b487588d7300ec308807300c208b428dc6110bfa0d6421281390596041213ac007074e16547d8425f813a001c2ca825f04ea146c35c83a7079d1b166848ce9087e2fda35cc09d000e165428786b902fa0f443e4842d17ae2e6c5fb870500fa02c437186cb20591ae604e80070b2a0e941e745d98c4220ca2c5d20b0b1610d421c8bee8b17339c21f8bf48a3709d404e80070b2a0d1c1e7427f809203ac13f4347874a311a13ac007068e0e9413a44f18b2a0f321a3c09d000e165428783cd09ae1f2216cc6110bfa43e212fc007083e097c13a841f1a1109d60c08c4684bf001c20f841d013a18142ca86110a1e12bc62383d102fa118c3e4400b871e3532003ccdb000e09d4003800b09fa3352005c00709ba) (ReplayFast.packedGroup 6 0x1c00183950b2a01fc1e484f309ae121203fc007000610541d883950076165428787c90896353421683cf010a3eec06b8bf70dc248d404740298152001c0018415011e024c5cd80b900fe33a40148221183901fe0038003082a02a45cd83b100fe0eec3e58bb68053023c0038003082a02a45cd80b9072a0ec412f8d0d01260494017807f06fa08945db80290d7e1af48b38c97041e31dc6bf8ca4844b001c0018415072a02a41d8825f1a1a2e6c049808f0076011c1a08b1718ee483c5fb4221a302440411040cf9ff22e22054c0cf000e0e9c0018395007602a446881a7053106b600381ad0005069e2ca85608153023c0498125000e000c20e8247044a01fc20a8c5301fe1b5c05481a70496138c62f8ca51a12081c2258ce9008a0de47eb424b800e000c1d381ad882a33d20d3c00702270e9c00184150bd6023a054c0070006024c03f808f024a091c20e8c5301fe1b4c37981a68127001c001841d082a2f5a03fc0070006105420e87ea80af001c00184150fd2023a018c0070006105420e882d011d000e0038003072e143c2868fc5000e01fc00183970756166c2fb821d0495000e04980030062341c1018d7f18e900c600180930226000c01882030152024c003807f074a023c0d68c7109ca015a0d6cd7f0125046e2cd824c80af015c0298d7f17862e24817921105664c5a018c0a90006015c0298093000e01fc1d2808f24a22f6c0189211056633040b8811b035a2e7a08dc0930006044e01882471afe492a054c0030126494c018cd7f205d000e054808f000e01fc1d2800319e2030404982f1214a107c25583ab24fa2f541eb8b99006205bc3ad88010d6502a6001800700fe0e94852808f0a1e340c0548b9902261f2422c841f17ea359c9244113812602a40018b99000e01fc1d290a500ba023c003807f074a340c67880c1083e49f49248d6706ca2fd40c5928c8153001c1d5807e8007001c03f83a5011e0b6404780030126001c03f83a5214a044c02e812d015200bc35786bd0da6001c03f83a5011e13941d58b9702de046a054c08f0006001c03f83a5083e4922001c07f000e0e9485280a90226000a110c16524dd00c60178031005a20cc5bf405d9afe1cca001c08f025a001c1d2803b0a1a08841a3838b07ae1d6c3b086d50ed611e42ab8003083e2f3c017918100ba305401f9231162e2ec2001c73f22ce000c1b0854d095622721c5c08f025a001c1d28ce3008a10d421d8cf917e2062c60b8365083e2f421b2c16307990d1e00383a5011e0b661d5925a844304b423987670e9a088406080bf05a6338c64583650682423a110c4730eda0b646c28ce28227001c03f83a5011e143c3e4842d083e0eac255811324b60882089c07f000e0eac20f83a5011e340c272924902262e5a110c12d08e60b643b78b9717a200b40b7880100b902a6047812d000e01fc1d2850f19fa494406080a90f9210b416c40a9811e04b4003807f074a49440548b9f044233f406090a519de0114016901e815333bc022808f000e01fc1d28cfd0182494409690a5083e2f6c017838a8127001c03f80a901260d1c1d58b9e87171ad435781f30da609fc8c08c24868f001c03f80a901260d1c1d58b8c868f02a4049807f000e0e2c03f8007074a023c329834709ca0eac5cb43cd81b649ea1a3c34700fd0e2e1d58b988153166c28785130152083c101924f18cd02a60fd850f0a2632a410081f518f5024e049808f0172001c03f83a5214a02a4110841f1c3a2f6a110c08f000e05bc20f8bda815301fc0478007044202a40b7841f178902a603f809301510886049800700fe08841c5841f17a90e2e329834789560c32110c093011e01fc0b780a9895648f2049c08f0e56001c03f83a5214a143c6819251012649240548ca3041e088467387c908b2359c5fa4221841e023c0b780b9005a01148b386af0d7e0856369811ba28a1f9a054c08f000e01fc1d29251012649240b78d03017200b439590a50076139464f820f0152044c67180450d5e1b4c2ca800d17e2012458b83cc8227023c003850f0f9211646b38bf08153023c0b7800700fe0e9468180b901224a340548ce307860e2a054c0db0225024e003841f00ff023c1108857111a082444682210a1e144c03f806f01aa07d42a7407f811e046c0968007111a0884287851300fe1e9435d81f503f62e6c049922f0f921d7c91887928127023c110888d000e046c2fe86bb1736143c7b883470a2607d40fd81f900fe1e940968611084a00ec2bb807b0152024c2f982148d7701fc110854f9736492c04782210f4a046c0968007111a18442fe84250a1e1d6491787c90ebe1ccc3c9407f82360884286850f1ff21aec024804d04a6203c40587fd1d4607cc21d854f00fe2e5235dcff9000e088401d86bb173601fe7fc808f023604b4003888d0c2217f4212850f005a02e43ac922f0f921d7c39986af0d7a024c014807f176e03bc60e4759811e02e4016812d000e00ec2bb807b01261af46868c770712325a10ac21520411aee308850d0a2607ec817822d03b517ce286850f007e20244068bb90a960f94409421587121f2c5dc411b800e22341c986110bfa1094110808f173202e445986bb201e085412f8c8f02362ed405c8cab18ea095c2f9411b911a001c10a86110bfa10941108b99011e02e445986bd0de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46047807f00ba00c491781cd0002014402a80530006024c1998c4318522d0c61d833f08760d8c919875500224a7a049c08f00020ccc5ef408f80fe0174018922f039a00047fc808f067230bc2878c43189e2d0c3298a90811f3fe419c8bc880ff01fc0144031805200c403fc0bd000230fc05d8339191500c60018031005202ec0588ba7077632245f283bd1926015e21f92ae80630ce401480bb016200045d18c2b077a0eec000805d06822d0c6278c3b008e2f7c1cc80af00060d2c30286110a1a143c6258469087e2be444186430532086442e813d147900a60148b9500022e140188b7d016a015a018c001170a0eec0474029970200c45bf80d900fe10fc001833f005101fe0188b81173a00045c28b7f01b2000c02881811706127c8b74031970200045c28031085a10fc21d8b9d173213d403f8b7d016e05245cb407f80022e1403f808f972e030c02bc339171500c60188b9701862e2c0008339170900c60008b8500060cfc5c0805100aa00c45be80b5171601745cf8057173a06045c180dd02161b8c3a883630a62033a02bc35d0b2a12bc1e8403180060cfc5c080ef1706001e06e80288003015400180b90166001c000925b16fa01741a08b9f17120eec5ca833f0a6200c45c080571706037403f836322fa48d203fc3bb172a10fc1de8b9c80af000c1dd8b95067e03bc1de8b7f173a10fc8e38704806302e4000800724b601745cf80b316fa0d045c483bb172a14c40188047162e015a018c0030a1a143c01c8031114d015e00080b9000e02cc5be83411712496c02e8b9f07762e54298859b0c26143c5c18b8f06420a241848b908063145c5c34001800e030402880030696143c2fe8035048e00041698c5d008e02141a08cb31f7631c406b80310a2e33f403f8093182e023c2bb805717a2331436c82bb0e5e1f0c931818f193e34ac6814093848e317490487ed17a1023e060800117e2001c169834118e232cc2cd8613182e0c840b382fd198901fe0608001000e091c62e82d3068231c40238035010a3eec06b80510df61c0436b805717e2013c6624057996600d402b40318182001c123800118ba0b4c1a08c71008e00d40428fbb01ae32cc0288cc500621bec38086d7009e2fc402bc27f0aee2eec5e882bb01f1013e02882e7231900c60da8053039100a6028805500610006059800107522eda000c0010752011c13f8035010a3eec06b802917ed000602b8047006a02147dd80d7000e0d0402e8247009e0144029800300660eec03f8cef17fa31ec6128c63067e15dc0da8bdb02c6023c07c86d10dae1a843808000811f2f6c1238c630576330203fc007048e0ef41dd807f0682000c30285950b36184c2878c031802305446a81b50a621d543478321181e0a24384826d065e1eea03fc0ad000e091c02e8085008e00d47dd80d7077a0eec03f86130c0a18442508341033a0144001834b0b2a166c3478195064209b42bb808f179e31bc62d902502c602a438086d7012603e2054d29b01270aec658408f808e00d40428fbb01ae001c1a0850d048e013c028805500060d2c19f808f17862ddc0b180930da21d341af8435224a140463a40938682091c6288047006a02147dd80d701f20aec634408f80060cfc287853111aa0a243a7808f18ae0cbc196898a811f000c019850d0a1e06d428b86a3029e2c7203fc6130c2212840038341009e000c019859b0a1a143c63c8c61184233ac68781b5067e145c29888d5163a1d3c3518321029e2b2a02ec39b04bd015e0428047006a3eec06b83a9005100c6984810a8053041c028805500060ef41dd86c519d2042c19f9308800f02fc06087a519160ea46484003800e023c014800302261e92001c08f012604940038003082a10740548031242e068a018c0070006024c04783a700ae09fc07f91810dae00c403f86c7082a0e546a68ce9008a04dc0248125005e00ec67a8379181a3f5c5db81fb16c9015e00383a700ba023c0498125005e00a4001841500ae1b5c67a8c9117ee138c0208d09089633a41bc8fd7041a082c6868fc71949015e0498007000610545fb8057001902a602e808f012604940178029000e000c20a841d0a1a144c37986f70da601fc90b8031074e09fc67a8bf709c6010406c8d0901fa112c1598ce906f23f5c0fd81db18be0814648407f800e000c049808f0da6460420a807f001a02a407f827f17ed03fe0038003082a3072054c007000610545cd405d815201741f283e3027d02a604780070006107420a805d074e485c01487a50126049405481ad25aa023c0038003083a105490b80290f4a024c09286d300fe03fc5c682b3057248a45c341ad811e001c001841d082a01741d3921700521e940498125173e01fc96a40a980ba2b14110407f8d7a085202ec07f0442017401481ad0152083c1068c7c835b0e1c0d640a983ea02a40498e1d011d07d603f80a9000e000c20a83b1011e024c092802f005200c467a827f070e32445a88bf7041a0f7c0208ffa80bb1654014807f0bc602a40038003082a023c0498125005e143c0d681f504420e1c09f847b0f922d4402e8ffe83eb00a4287851303f607d49254221800e000c20a8d0c80ff14342878573000e000c1ca850d0a1e17242bc806300e601fa054c029011e030405f8c8a80ff001c001841500fe1d6c1ea8cf480ff) (ReplayFast.packedGroup 6 0xd222e7c5f50629164e09082e10e4d00d601a88b88aef00d481842c3806a0b0a207c035081d08b601a822c8aeb00d43ba436f806a0dba262c0350989158601a8a348abf00d495442cd806a0b322abc0351c35103601a840c851700d4145454f806a412a148c03505210a5e01a82968a8700d43e2431f806a0c7a202c0350809150601a8fba8a7f00d42ba452b806a3de2015c035005501e601a80788a4b00d48da44578b66115a28bcaa906620cbc52a44fb8c224c0400144f58b4a187485187b31f9112ee3349284893f183c119825a89233f8c2464479806a0e647f74109824204221eec38507b901fe06e807e88b30a9c54b44038976100a22bc63f08ad0e5e3108396884719b444b43df8c462d721ebc62312bd0f562d9873a87a3186c43543cd865613ea1a7c0db069d0ed620592e0874b102c2c942d18c620b4216bc63105ad023e020808e83d7197c0f543978cbe42ea0d4c66303510e2e30f8ec6870318748dc437d8c62478a1bcc4b321210d961938f96861f1a9c7b0829f2352161418743619ea240d43a4435f825a04ac32c434f82d64a2216ac63105a909be01780bf04dd0ab601a82ac834b02cc0d243478b42168c54542fd8cda0a9c8e842d9815a171c83742d38c6a18f459242bd8c7211b48dd4299a5be043a146c25904ae3ae2134cd8b1b0609546cb4261849a09442cc81c31129009e011802702c1097e1c0834c849718c415582d680771ce47f687790fb212442c1867680730b8494340378b32093a01ac035007600e401b82ce812740cc80483fc80d3186c7dc40678c36133a01ac03500720cd4128403b80764bdc033883b04be21ec1148069119a024c192829f2312230c2d1882123521f3445a8315028e052c7a5889a844b168c0a7c32b1ce502be30f90f0812700ec033884880d70fe424840698d26024c01d88b11196187434c88c30ab2168497b883b0b5a01a4035857d006e09a442490e504ee0cd42e787ad0e961474018c0311dd60aec6ef403b815e09a44229273046621d401d8323102d00ee125803b015e49cc1198875065e024c4569189099e16842cc822721ca09dc13488450b6609fc3dc86330c7a1cdc13088b6815f097c134814f015e09dc872414f8c6a46241258871108609fc1918810815f00ec049863504d2092c0a78225015e210413f8323100d0896034918900d600ec049857d0c6a092c2d980370c3a16842ac8f730b9e3b2c19787ad107e1d2c018851c8077053c01d8225051900ee0a78847029e232430f9189117e092c01c803b053222bc29585491d8e216214cc61f029e3b2442c428d90b221dc06f88c884ff0a7c89a4269806e00e476e90e484974bdc0a78629106900c615a803084430cbc125414f829e08842e4866f1f9908868c482210072210c7b288ab0b4a09a497b882f0662214a134d2f7105e39cc438825f846649ca110d1890441092e1148680844308844294225806e00e43188f6a844318c401b80350072088406f8f6b1f3e21c2110c03500723e7c267421f8ee608563878fa6840b370c6f984e51bed07d617a829d0579073626586711ead072625780b186ba077405841bd851a3eca0d6c4b31ea1053e01b8035007612ac21185010769019e34b917b00ce00dc01d806b0bf2181c3258485084d04fe73682bb1ced044e30a842881ff17e4303842881f3185421340efa40e1232067cd1d1b7205946d640b1815a01b429240af90ca024c43b40a98c36481204fc61d1d49024e3139172811f00fc6b580431c1e38c45fd8bf9011e4aac0de81f11c62010c70780930a7e38e45fd803f1ad6023c1b8854117f24aac11383c5077638cc1098e130bc6172c418888710aa191c04f90db1189027e01f8043066216cc1328f9d0d0d024e71880431c1e023c5fd803f1ad62fe42af92aa811f00fc6b580431c1e38c45fd8bf904d24aaa03fc11f247d0176851891880630ae46f440298c8a150a008d13911fd001e000801117be001c5f880c306722f92003c00707522fdc008c003069600c42fe8611085200a402e8011000e140c03f804d0776112c904819a80ff181430884d708d10176018804f80060d2c30885fd084100c600883a9000d00460088339005100460088029000e00d4365804e802300a4003803100060d2c00883ad020212ac19c86290c0a16542cd8249009e48a40c380558bc60146347869e802304e430985fd0022041437c804fa4d62e9c05b8c8a8063494c014859b06660922014c007000202bc001834b0c0a18442cd86130062013c5ff80dd00aa30fc05b80c3174630ac02383410022091c61480f5075a309c6188321005210646218051043e3e441a78c4f072230d461d846506120b9c21d8a4880a330c47df8bc913d20c9c474404f8002001c028804f187d0146003800100a20172018c007000201440188055187e017605b80c3174630ac00880ef048e1c1a018c03100ab0004003804f8752311a018c00117fe166c3098c3f016e030c5d18c2b068230a43148c31064230d4173830914ad00a60008c27068230a415987570df6013c61a4011806a144c288809e800f00a405d803100fe48bc0e6801119122f9405d8c8f0876000c19f80b1174e014c07780071809014e001834b0c2217f421340118002023c0088ff906662f7c38b8c288023023c01480b1000200441a083331745)) (q (ReplayFast.packedGroup 6 0x121207ed02d201e0baa07dc11f025a369a004c03305fe1ca4396874300123f5a076c38924e1036e12a82591abd036606e8592801b1374333866d0cd219ac076800d188231343f58c49083210545df8c3906fe036c5f0811d01b209d409984b30e0a4abc36f86e3187a1b4c3a18753009a0e3c07d80fd06a20f247ee86250e9e2c3c7e9814b053e16944d882291e7904ce13a80ed001a310462487eb0cd613743338419177e036c5f080d9023a105461c837f0cda04cc38292af0dbe1b8c61e86d30e861d4c026838f01f603f41a883c915d62a8c7e983290b4a08844d243c98cd2199c23f869f0b920a5c1ec80c3185904ce33586690cda199c49f813315790d361708a7684eb0034076866b0cce3134334866d085a12d425880130e9e04ce59a83271865036e076800d18821fac26e85970dd20f22006c66b0cd21cec092834d09c2138c13a8cf3082a335c0068c1902c6036c8c0916f0da2339436e80130ebe2fcc2298925096624c2009c4b5096224fa006c34d09c609d42708cf30cd6137420a8cd7075e1cec336808702c2009406b80eb17e6169c6508133001a05c465a400d80820494017916f001a004c67286d70fce0b8c7eb8c7307061da467f45a78cd2165c333833502861a7c2f18cb5073a05c43bb434d8e760494335866d09ba33ec2728d051a16105466f83af06fe169c676833f069a1cf436d91811846021c0b080d70fd245ba2d3c6e919f60dfc0608125005e19a4333808f0fda050c653869f0b920a4c2d38c948fdb2fec1c787770fd305c465f473b8e7633ec5ec84e51a0a1064685473b89c2138c13a8cf308322f4a37dc73b0df51dde242842d0e2f1c14883800c8dd30e3c22985dd826e121213ac4e319ed04ce33486670416083c6468cff0bba1a7a076c4dd01da165c19c813307220f22099c6690b2e199c2f1869e81db09d43f680ed1a0a04cc19c8337197e329c64a820b01860e142cb83cf194e04bc667866d02fe060c611808f17f60c241708a49109611b47cc427581da1fb42cb84df199232e40d781b107920f3c7e9804d02fe060c13a807881db137437486690b2e199c1ce80ed0d3d1ba609984dd22d90c2e0c183ce84eb201c185415386b21d9a099d09d0b2e183430183cf1fa6060c0bf815308c610b4334866d0cce04cc5f58c11199a32b47ee8419179605ac13a4133a13a165c1e483670c1a180c45183cf018e04cc03c8fd3030605fc0a9830b0dd20cdc3f48c9a8dd319ac334866d14ee29644478910861719a4333830b06122f743748aa1064e2442374c2e1066e3022185c6690c1e19b433383371fba1c5c0ea82d082a71834301846308d606743368153199e13a461187811e8a32fc7f283090511054e306860308c610b4259880717d630446668cad0616054c20c8bca82a71c140b586df04ea1ba41928152861719ac30686030cda199c55d89bd14ea2c9c18587768267183430181330282118a3f6c7ed02fe30640c18cc71fa620241848cb4901333ec4038bf30cd619a4306866d14b21d3c17382e1057e31cc0fb8ca0900f19ac33684b31002292c198899490030cb419789848fdb165c1e747eb989a137c62247e9995a0b845f447e785c60b8405980c1017e0ea475a8ed51b26099c3edc21303e11f3e11882488f9727ec50b832f12dd1f1608e82e100721f0e96f82fa8f77430c0154731819e05cc39842cb85ea079416547b39f66419486e82d9050e3d1a3d7c16b02da3462067cd31019d07fe12b81fe8f4b037c4b1479981be133a3cac4b312491e4e1a9802a8f0f07941e844238fa63e9a054c5a3015100d601a84228eeb22d47a282a1065a408a3b9c6750c360c323b6d0cb1f951d9e200847d084d0b061c282c08ebf036491a475b84d6085c343473f8b8e1cfa3acc32b12211d5e49384b712651d564d384b713651d46320863d0c7e29823a7cab109622af20a2c1af0289032606480788e93012c10b80788e7f02b483443ef82ea05cc6e143e987de0fa403c473b8e7612cc25a8a0a8e77286425b8a0c8df728ac51184b1142d1b1e3638d391cf605d46dd46c78df605c4363473986621862395cd531bce05bc7414727927e245419689028e2f11d44f4470f94f60cb45a347078e0e2b24541832b13911c1e383899706622932383c32f065a261a380c14b1a6d0b2e32082e8802f005c16581608b9f293c819899888ef3d847e0814b08ee12342c885ce84ff0c8c13f46fb8fb6378237cc229065e0c4a37bc4eb0f9e19da210c61708420d2c00144318c721e643c890ef0a6610c432a46f3855e055c18d46d9872215ea36ac5b123951b2e30e874b0f22147432b81c305e20b42363cdbb02e6347a362cde11bae0b7c6e546bd85ea18ec32c46bb82b600aa357c15f063d0b5610e822305a9085610a84408d474c2c21246a18b5e16ac86a4111846204422a3c795077e17542a3447588ea0cb4198896c8d0f0b4415481f088e7048c1bd843b08e50c3e192830e8d0b030432c865506be42a22f6c6430966424a248c5e50bda1242340c4b30c861a0c342877921f919c60a387ae83ff07fc46d4663865e4412321c4b30fca266c32190ff099d190e34c8642862f0a840a583168c8712cc3f290ff0fae190a329c5f50621190e34186850f0e17942bf8fa51539189e09792a286cb052c1b245f3836206bc03c45eb880a) (ReplayFast.packedGroup 6 0x15f62be8d1284af095c12a82591ad9095e6b882571c8d036e06d8dcd04ae358205fc39d0732178a05dc0bf1cea02ec69f40bf817e02e46a3470996622d8c59a46e980060e0c1bb8cee8db70bd41e646c581be2a02360c2a114f91afe023804d07951ace11483648d1b2adc4dc83fd14e11a2e1b585808d133d8c331462581be261a30ec74d06c5174606e92348a5b26142598990893f184c24f409f8c6e027a1eec4e507b907de0fb852c823b04748cb40fb824a03ea2c0c5b90b010d0e30e834286df19341b745bd833241ac075802a8817102c23445a18c8223a2227c191089e065a13dd01d04f515f612b8d428abb02f42ae4565809a00ac20283450851155631691a48aa7145c2a98ae506562a7a2a9c51713c90bde17b88228a5314a43d641938232064a2a2c5451296004c49845458eae004c3ca41639e1a39a40b38e90819f058c0678dc102ce36c2067c16302e2033a0b1cde51d02058c72a4541997a059c60f452d84d607e415482d08a5314a478181671cc914a629481671e1e172c76745299c9e172c73544798de6431c082444d9ac634540b48d72882f03940b04373958e0c8c51442b995ba1f12039c07305710bfe16682d680e701cc6e882b51b890bae0b4816b1aa10aee2e882ea851b182407a426980fa03f2093c28d04d2049c76c42b79fd646ca127c2b7049e346c0b98dd2856f39c469a81751b6900e60908038849f05bc0b88d4482cb0bfc1278d5102ca3952127c1670a8909061208e7484871b146b142419a8e05bc6ea42278f2617aa0ffc23d0de61eea09fc0d91d9d049e12e8ea681ff184c3088540819f05ac72040a9859a3e32040c6390c7618dc530407385720aec15b8e9880af3e341678613201900e617181fe801f003c302859510d100de5ad92a2801f170c01c8073001e13e404a84190cd2167c80682430d1e182416b930f006d00e6039800f013213e404a81cb082a104c20b86690d161a3430b859f046200e40a1915d090a0b0c03285ea8073003c12180378c4a0cea007c00f0a7a1724039800f0afa420c20b85bd0a1e10543348241075e14b41db9080806336f40ba8d3a805f1cc406787af1a5e36aa007c0730832136c2be83350d7e15f403984f9012a10540078049026e11e41d7400f89b640ac03984150b9213e46429057012a15f401b8283066a09dc31286930826105c20c8f6f00ae03fc12783af044e0f4c1cc8195028e009c1b986e9001e197405483510b4200c2007c12720861b1c35987690aaa15942a981a1001e1134040400f805e1a9436e85a3234e0ca43e687d70dda003c360816f0072352207fcc550d11015e2be807309f2025419a8c5509b640ac20a85c9190a415c01b86250d26104c20b841908d61a2409f83af07a60e640ca802706e603fc02b865d089b1da4294844c8d1319a436d868904811afe7c6860921b51ace6948d5502de37a2226c327140900de1198f4d089a18248a880368afb189403984f909b64a9419d81430af919260b881731a450716191832914ad025603b917481031da43af8529143e284c50289f507f200ec1fe400f8d621c2435986bf02f20254007808120f2071439440ff81fe015e7458e871c06015c74a40ff8ed215942d18fe70ced01ce34b85c309b6201c03984db22f6192407f83a70f921292039c4db0b8601cc403c13d0afb2714242454582e634ca17fce811a7e05b4720407389b618942e186690b9211ac27d8f87233a27141d9859f090a0d2c1ad8353046a08c40398061028604dc2be802b23fa15147a186d10cba0654054917b01e20cec3198f8d04820e0448687e905fd1fb6696816f1b511fae4788949064a245a3f4c965123e0c9447c47ad9d2639d42e58e8c851b0a3413446258b86141426d851d938a45b2054c94112a624a4054895080631eb43a587910062187431288f88063147401888f111f21f7447647e78486167a3bdcde302c6394a368c77b0da237023bdd0f702e605c469246d1903634fa32ec5c90cb9049e36881268cbb490c90e410d8242043232dc087257d179632d85e50cb91b160b78d1485733a6c76182b91ba50bfe74b86c505fe1dde70a8ee505ce3aa2294c5c90a52156451645eb8bd600aa09fc13f1b6636dc15a8db88ea71ddc3a98de305723a823bbc753056e0ad46e447698ef642e45ac475f92ea15644bd47539d3e376c15d8ee68e8f0e747d6402f805e00cc0168d20824f049c6cf81211b6d1d162a5855915211cf60a1856384360c122adc38f1eed154e2ad85630aa62d5a27dc5fd09f51cee39d8eed1c4e0b8c75a473b8e76385c16f8e0c8e770b841738eaa82271804089472d810603f22a0c0f50a811ca66ec8da51b9e44ec6e343cf8b860f3a374c0410dd1174605f85d085d70bac2e846d1824a1b42175c0c305d50bfe10382b905fd1ba602280431c151b6e9368219252a4bf236bc04b042601e2360c6c11c0a0aec70a413f827e0adc15c8e6e8d830adc15c8e06806f00dc34745a7805e4962076c20f01d915962d3830c824f049c092811d1bf9157636b86c1260d15562b2855d0aaa2d5a064c04701911b4e0ea8301059d1b46095811f1b41174e02380c500f117463a387451b11169e2a88b368b2720e442d80a5119d0f261ce848486a3174c2bf85d085ff049c8c982fe85d702d46bc4275a3861bc2099c69f09aa))) (q (q (ReplayFast.packedGroup 6 0x2b2458d86b313910ef60c883bd03290ee605a8f4a86f7186c1a7d1fb220502d61ba8095016a0a4c34c834f21420f021b9c1370b720dea1a7c37505260d3c0a3830d016a0ee4043865b07d615541e38ed301f60dcc5a98ac91456272459f861b053e08a42d28f3c87d705241eec41d07590f1e3188a2f0d4610a42428353028602a21b9c30d0c6a0dd4149846b078e3d9c36287950c360dcc74e43c786ea025405a829307834c3c19d43b98da24a9409e837b817e12121a7c375061a11ac14984a7069e2bdc5a98ac90c72186c193910306e71f4c3c890710cc10d3e1868345869e037c362834514d50d3e5528ac710c22aca065c0cb16350d164308a5c863f191c150901285cb0cbc34487b8857718248cf42ad8b56270a13ecf67157d09d67f687d9239109be137872a84e746c47b186f884df0fbc6a081711a4d036e06d816f0af902d6281826e807302d401c426f84de09cc2dc851c84e70dd4137916d071e12920f6c3291449071e0f681c684df140c0c08187095e050423583c922da28bc2ad839504de136c13a90570d3209cc379823d063a08fc2f5427384e60c343ab87950e621c1c56b8559044e397a13ac14d0d3d09be0c08f4a84d3168c88442279636052c564419380060d2c1d741638bfa184c3088420821315c42b780788107020c0f340fd875200342cf40b3a54a178a051c2e10211013e0278f43016603f40518163032604640cc815b10ca055c11e8227034b0d4c1dd83ac83273e8c7a64163863e06542a28119019d028e07e80b30146064c7ea81631296241417283311e4d064e07e80b3014606948508233205608f4249819284a30d141d641a59e1a214c18686af0419064e7ef8ecc825308cc24340fd8166028c07e8129093a203480c8545064e033c0c980ad034a39540a58b1b065e3bf2094c0a301fa02cc0b180a681fb028c40e80fd101a151480c832702523a020d2c755139104a6783869f0b920f741f28f0281fb02cc786881d0166028c1288e9110a605cc072912b1ab903ae043841681673d0c07e80a31e7602cc0c792f70e0e03aa059c0fd014609a409482b325ee046438380cf1b2e3a1472d8def0166253a094d1db01f6033c6f28e551e0e3a046c88efd1296245c094832f034909a607e819084a30c34106c9491296249c09dc861126503f60c6818b01fa127c34f40fd81464bd43838f211d0a38ac6cb8efd016604b407d81ab0de21bd4807876b08e63c5c66684d107824b648168021004e355c03d802b106a403412540fb8fd60dcc3f58327065227fa075c3bd07863c6c72d8f211c563c5c21d82c08197037c53540a78e620c32051cf4301460fd443b80a3014e03ac40e83f5067604d408c8197019e032c1dd8545055a3cac13a8e691d223cc46fc8f35008a0dec096820d04dd028e05380eb031e028c09d8335023203ec40880cf01fa39047468e791b82020c05b9161069d03f605980fd0e5a020c733413b90ee028a07ec0b301fa1cb40958ef48147029c0c78855105e3b7c15d80fb04b2028c36687190d3e3b7c2e4827c81f721a46cd40a790ea03ac0ca80eb067606441de80a7078620444178269019e094409d8479075a3904402889101f60c242948aaa84d32074075833b03220ef4053882f10220f1c34f80fb06063e1c3f487270f2620cc43084f684a3059c73384e51cc9068e2a08c4880ff030403f40fb8dd6224433040eb903a03ec0c583f501d606240c581a304a2046436842518a8a3a447988d9d025a02e413440eb81d6021c0b083a7046619b411e81890b3e0c642de861507720d2207dc0fb04a20fac1fa449381ca021c0b083f18a863d32128c81d01f620d443a833b0d8609421f5c3eb09261a7a1f5cf7d0d3e0c041f583f11f2120d6072808702c208f4432822706a60edc1d640fb90ae21d442a818d05763b7c4178811106a0aec76f882f10e203ea43bc5e10d3d21d6149869e906b20d4438c86904b2028c366871904fa21ae2e4869e90d336642728d7a906b20d47474865847a1bcc01548599aee1d3a42bc3f510ab0f9434f42759dc63b842708e74834735746ad84e11a7d03ee7478d9b01f6068c12c827490a73a440b88df890832104793484b89ee24b2424d029038a2114197896a908f3f745048327148d21160e289e8908742cc47b8961064a2472420cf2109c23a1241fce3705ce3b02076c12f01d920ee3a8868290733d0c34f423984723fd241ac1711be920ce7ee88fc90630e4c1c68348839f073c168479392421e4c4b2482f9e423c6c2728e84905b274c4c4899901be273a32bc6352356195a410cae313c6029454e481b91ca4bb44d048178c7e190452e48059c023a2421d8e8e846f08dc40248119e0e3a042728f0287eb0fd440884e109c63cb21face8f1d22137c74643f387ea0fcc03c4813846200aa408cf2f09ca3cc2396c12d09ca39943968d98893f127c7a642978202040c01582971fd120366bb8ac88d8b1b1456348098b36184c2bb8320900f279c8038ae68f4b1e9426747ed8fda38023d2c91d0f4a242a3ddc099044d090e1218d7a8f5f037c48147ad9bde396c0b48d568f2b2cfc55f80df14f11e4e56d89688db72b245158a83168e1b6c4e446c58d8a2d4a3afcac715920a2452684f5157d1d5e5a68ac301be29f2398c94b0e53241406f89168afb15f412a82591a21) (ReplayFast.packedGroup 6 0x6fe19481bf1372125c4d241bf8c460ca416983d7053606fc2a883c10716296a0dfca711e9a0cc40f281bf1d590a6e267829b14e50f5e5918a6f05370cc48d142879f660b64143857083d700d403384bf07ae07ac4bf8a45147627e43c38a4083d742f43ea879b03d62c244d88a69161a4ad458141eb87f242f43e986230cbe0a6c8878a950c8e0fe45b68a950b462d540f543d78cbe2bb45978b331652288c30d85a90aa20f5c3e9843105370a6c7a645719e8e41921b6c55f00cd07be30d86231425056e26381b3015a0b6482481ef02b616f41b68f388ac30fb43118621208e28c22afc5bf0a1e3e1a2aad01b091d150630d8fa68a5316cc198829d21924b2a25fc4bf23e11476522862316f513de178905e8627037c5384067806a1a6c01a869700ce0c4c01a8ae7155e131c0d98ae31e822aec25b869d15be0f8c82384ab15a2141c2358ad6862700d434b803500ce0c4a247c76916bd1236802880688af158429f4313a5ee0c4a1f5c4b715ad0c4e1f184ab075a0d2c26383e30956411c7a081b30a0e1a7423583130296115c1f5843a88af2c3c5bd8b6716f218e41c043eb904202948908a9907022a2a189cb3116c22cd2134c32f0296115a033c0350d2e019a0f6c61b0ca9019e246803500ce07b45708a9b16120c9c7a08b2f02960fe401d83fd25ee27820f6c067006a07b4558803514b2191c0d984c715ca186c1f1904709563e9c56985070fa615646404221826a467a0f6c1ed14d2088497b89b084433d04576814b0b460cac7d48621091d07b697b8f4103da08841f5855284433d041f58b3313ca08a418941ed9e8206cc263899114ee08a41fc81ed1e8229dc0a58991064e472401d87d3252e1e442f783e3208e12ac546850708d646ec2a941ed9e820c4c53b4067806a07b40338f4109ed019e033879914c5019e7a08067064e11541f68a7083db00d40f6822114922ab430d852106624bdc4c9422184d24bdc11042698c42186c8238ace84433d041f68a4b129a26520f6c2690b460c9c11081ed0f9a1dd497b898284d30c9c7a085ab0c7e1c0428e861b14e60cb4134451d8b561c0431f832723464bdc40044f7899e2aac4308ab6898b18dc058c5a90aa240440588532893f1f3414f814b116a4a5a24bc63f136e0f044dd44938c6a09fa247d04715f90c4e19383f9029600ec189448d8d3a00d2239c9f701be290a21dc98f01be278a21ac635236110ce0a38421813a041c0cd44178fbe1a9c881426984d23eda1f5c61b064e440c1508647064e1f341f588b507fa26fa1faca2104fe26f21f7c7df0d4e46f21f5c7cd1f9e1f4c32f83f922310f7e52189e306460b921d1c329064e27f2106c327108900d601a806b124e08347de8916841b1a4c106894922f2250c2d4890505421994186861b0aa210c4211406b80d61a4c01a406b806a1a5403543a18296194c896434582960d142c1848e80d700d47de806a85b7452416d84308277154489c406b806a04ec0358ac716962c640a5830d1502461436787370f364ad48bc8b4480d74bdc03543458ce61f347e7814b091e12342c885f51e7901ae186861b027600d403583271586265c1a28fa680d70c3430d806b1586265c2d18673068b1f543cd84db0a7a293495a828880d70c341a2830d0c36168c33987d50f9a1e7c7e788b500d60e8c2fa82a10296261c896917914f60e841e843c7a0220e8612a90e880d70e8c0a583a11e7a269c2c8806a874726cc1fe8a6a874308a41fe8f3d029629aa156d00d075d04ee09d8034802b0e8c1d0801484e7406c4a040b5865e09ca01ac0351e760ab201ac0b5124e0ab40af8933100615dc33681470466096c4a580351a6d0ab605a80a683d7188c194867303d61f342c69126816b02d424f8374806b00d41564365895e47c2176c411098909f629d841f0c5d02d631480b4846f19942c741638c0a058a05ad2f7016a265c5638ac9046e29347e587df0d4e428c13e4237816a265c5648aa50c7e2b1c4ff8707221646c205ac3c707d62a0c57b83270d3e02d41868365046e2cfc31687730fa61c743c882ed25a628aa176c2f5227242241ef42378c36191c150826d114a0c9c33285091d3a1f4c390879120260fdc1fc8b1b05da28ac31884a71e9608dc857856085db191c17a86bd08660fbc17643658c362a0c15089c90e0e08a41b28b1b07ea1d0459f43f584520c9c2d292b91e790fae97b83ea87df077497943eb864e205c38383eb061a037c4c382210b4a3d9c3ca43eb87d60a7c15089ee87d744d48d0862312e50f1e362830c8783168c30d85ab204e125c3ea87d30f361e442a886ff086a19521dcc5490ed907b619391c8816b07b405a800f041b1a544a241ed83da1a4c05a41ed841a07b479d420d816a0c34007820d0d2a0d165618b1502960ee2106cf4b03db02d4517820d0abe1a540078af116962c5485081ed061a186c32f83f90c723d3414d83450352440a106c0b5028e003c186820d0d2a0ee68218af116962b0c58a86390c360c9c1fc83b9144a0f0424687790fae3a747b38b3887831b041a243b987f20c9c14f83451eda06a4513434587f212bc29e8b41221e453a106c0b50277134c81540b5816a1a641ba40b5816a08341868949124e252c7a5813a841b02d4186820d02be1cc205ac629016a3cec1dc830d25ee1b1438383450c36)) (q (ReplayFast.packedGroup 6 0x11848e9835d0646212423a83310652206a1a7c0b103c7135c0cd407380e63b1202dc0b106b20fd402d40b59e02078c05a410ba452403202dc0a106b202c4085805a84eb0c3407d834f0db61d7c24982748217135c2c084530e21016e1ac802f014212fc2ea83590162100402990f90bf217ec2cf808904624b742ab405980b2042c02d4473899a40aa191c847222e0a24191832708e512fe33080a086b30ff419d80a106b2127e3c78660841b154c2f287c10f7e1a9c7a28497220642f423a820c86b30db41ac449b8f061e043538f450cea125e801848d100e3f2c4d0435981620284200849708c60f54326842706b20d6c33092c30675125e0c4838ba06e0282039ce1100e6374c3e28ec2814302841c58285036620e223bc36708c10dae11e86f3081901b620881ff063a0dac036440d805610344374451997a003407d42b99bca3ba415c8e2288930dac05592ab04620a321eac5f90bfe118a0b4cd5102d23952121cee91bba05ac72840a187aa0e2c14283e3107101ee81d85bd048601ec12c80a087eb476c38843d587ea0f521ebc33b02860f5a1fecf7d06750fd61c580b1098611ec28343df88a211221ebc56320a106660cc83bb08c10f561428374871718a41ea416782ce0e2a146c40d0aae0a3401543d5850a0f1e255869e87830eec23441bf837e138c26f8d3d02ea36fa0dfc1bf09ca3c021c5c77b1cf90db626b80b0869f0c3451589ef01be27fa0b7cef91ca6387c00280d91dcd00c60b7864900610c466058c30837706ec7a6430580c60184182429b9b1e386401c8eac82df378c0b78e7c837706ec82841678536059c0b88dae853738f40b58dbc82df05bc6a7428589aa02c213dc5510ab2272a13ac9c7130e270417a911a83df0e1435a41e389c2137c73e41c59e1a3c1c26f8f0282d305a46f241bf9cfa3a0c26f8e7e82b73bdc77a84df1de503be2dd822f050a0a6a050c27b014102d678284e51d0502c605a8693016a136c077815b142a284c4f5869503de18ec8bc8a111f4e283c3ea83d10f360794058896e82b703bc05a815b09b61a5497b917921b618243038f4d037e290c4fb8a3f12fa28e450392c5028e128497841bf838a11b430d81bf0b4621b44f8897705120cac11482a10b0d06fe8598a0312f206fc4f941c5899e27d44bd8275140906fe1fe8feb220506a62a4855482770fe425881a881df02d426d869525ee45e486d86090c0e3d340e280ef03c642f409d81bf0f9a051c0a588b50942296c4d282250d19078e5838aaf14ce2c2c4d785c1160106fe31190bd0fa61f3445a813b053e4a5c1c5831082772ab4144899314921e1c55540ef89b61a5497b917921b618247a6863302b610c40e281bf053e04ec077861f03c626f41e38b2c81df2cc44f18a9d07f212c40a5832b01dd06fe8218289037e2b7c4d08ae30782295a0dfc623217a1f4c1a7846d037d0d3e55c894714a904ee31190bd03c61f4c3e68791116a04ec34683fd14e629bc189c46d10d9071619488430646206c0e28ae307820a220dfc61f217a21b43e981bf14a50c2e236827f8c3e1af20adc0350d22056a13ac32704ea0ff2134c6350c36087a11bc313156d078e1fc829f029608da05ac36d0d3202d20dfc7910d7902d61a7836d0b7206fc14992f7140219842a4849b086202d41ea83df0966078c31a849704fe052c86789ae83c72ab458589ad053e0cbc85b40b58c7e0c2c05a81e31442281c134897c83c712d431f88610c36078c23b866312e10c2e25a863f07ae187c3ee87c10f7e3f047a2867f0b120fd43d3830a87af12d431f83d70c461edc55c827f1375126e4048f86892f264c55785b3114102d650280b50296287a23bc4b50c7e281c4b6861b0b66078c33f443b887626820f1c46d0fc21f943c886a90fba078c27343f58c3e11b425a863f217a42643e984e70f220f4c8b187dc869f0db434c826d06da06fc14992f707ea211c330854908620d3c5878a17156226c4576849f21790d3e423834f148e2914881863908da186c8fd434f908e0d3c14f84970c7211b430f86550f821a9c33a8b35096211da24bcb3316f614741fc84b1029619d424881a8869f2b94573863908da187c1a7443189a240aa1fac5b91f0d0f5626e86fb141627ec4b787cb02960f542f643df954626942498ae886db18a41b640b5940a290c4bd832701690f5e1ef8ae286db126c0df430b87ea2aea11bc237244d0b4e0c2830a853703f412641eb9bba39e40b78d4a837f00d434d815a827726dc4c289b912e204ec4dd415b806a1a5c057c0672142019c01a81bf0d3a056c16984bf2082157c0578a4313ee28fc4be829b147102be25f855f207e3cec0a380af135e34dc4de40af815e133c54c8b07165a2dac30f83f903d502be1e38d371616299c1b680af16010f1e5988a75164e0f0630f92d086db2c2c17a8a6685a71a74169815b82b60a1a169ca4716f62a8417a8b790c3e279c878855f16e507ae0f283310b5e142c14e863f0a521ed4710871f087e0bba0dfc067006a0db434e828703d61a840df82d3078228440f7896f1426246c50743c190c21582169c623217a0fb43ea87d30f9a1e6c3cf8f450d421d447da82d30717260c4d589a9259226b2169cfcb14c6298453285a3078d06fe01a869d00ce0a1c0f584bf037e287c4b889ed143a286c14dc5510ed9) (ReplayFast.packedGroup 6 0xa24039855306121ae20b9c4ab03b505be255859501e6178c0ed40f381ea082407940f581ea0cea0abd209032503d62cd925500a718a40298157089618443098513023606140c080f50f75055e19d84ab00a6055c2ca814303b602fc845921104360a520abc0530c261434287839d0ae617dc96182d5043a0014629850d0a1e23ec47c88f311ea23a434a84f504d904d6001834b075903ce2878511030e135c079412d825a083c1018c66825b32a41008c7a8253143428788f311ea23ec90d8b4911ed049610385a681d704940958bc4807f00fc1a08732808b03ac3898c42807f011401f8bb08213087416840f3a60a13c2044c089188503c6801848d202d03ae097812d185d02265cc8173196d020e6058311170a05b45ff406d89ba130c033402187ce0f8400b401f800a00842db8669003e062c03684d90232012431887e70b3e022408490f90c2a10140dc82d680db00bc26c81188043007c002806d0042183c04180db866a036a041c18b034618342ce80050676020c164824881070eac0c7818b000a18c487c818906e50086149801f01060014075845b00424132075c01f0232020e036801f031e062c00280cf07560ea4318833b031204d4110816f0c9e0b5c2da82ac80430b1419d401f8d2a007c03680210526020a06dc24705a1020e26b859703460ea42f18a010676068c1d5800506060f240c887b11fd2020a010c06d0042175c3f3402189ae008403683ab003e0014500866106760c0c0c883c907861ec47f487ba804f0b2419d4021803e135c0678a01009e1074375401f800a42840368087000a007c24a80eb004e44ac00e80a901e60ea40c68631060643e42ad814c803f007c26880ea803f0a4c0028087257e18c421483a7084a063419d8143003e156c2cb859d0c06183c33585e304e20b5c010907d0a8d007e04392bf000a18c421286a301b6050c3048485099a007a06dc4250d46050c0eb40838156055a036c0d70526001412780db005e1a6409486d31f3e14642438f67254a09ac2ce80f1031a02347c686c701060074181869500da20b41f9826083c7019403185f683b7136c34f411da20e04720ebc44709090626227903c82df18c415d415b86fe4a8a0abc3c30bd503c630780f10119045e2ea8088821726344c1846d130d042605f85dc81ff49345c28c3102ea2ef206dc02f092a1b42045c4050115035e8c1841f230d02ee35d81fe8163100495982c308c5020e12c82550105007e00f912a80b718ec02d4025804a1ddc70c82e31d590286200838d0726117c2fc876681170d6c316842680f738a46ca8eef1d6e00e476b4005800a0a4c05040258eee0b8416f8e08800b028434c80b1000a3da401280050142036c084808b025201ea045c3370da101ee084802506da01ec084828501421a7400280b1004a0db406d853702fa05fc0d881af033a008407f846b08fa005c031816f1f3e14641e981d704221c1c27681270f0601b48fb882c80f7009c01080a1000a036c2e481eb048202ec105903b00f60a040c4808b0e2a1fb40b086e101ae028a084c025016200141b681090216021c19b830507ae0fc2085c0db02ae1004043823d067605f47a686010c121594234410981620284002802506da036c895811701fe127c01280a106da0cec0bf903681ff0f5485840db8f460ff2041c0db1ae901f683e912f03f101b621d89e6804b02c41b681db004a01f40c1806c80fb0c6c304831d047e10441b540258212076c19b80050142172407d802523b6060c3d690b5089a082c04181e700fa34ca012c00503b60cdc08480fb06da028434e82850a3200941358f9e81f73ba4728816d1a9500960f180251e1a388c77e8eb105c209542968706804b211c07d802501fe12cc79341098212076c0c1836d071504261b681db08220cdc0d881af01421a74002815b0212042c12141098b764bcc769822f02123e2c1f985e28217001405082850162078c2dc83e50b02474c330820b08a20d742a4810b041a0ae477e415b866e06c40d780a10d3a001414280b1038a3b4c0ad41c58212406a0adc6eb07ca16048e98661083a0d6c1ae854904ea056c0e2820d804a0c8a0f1ced9004a3b3a0edc36d000a06548ed80ce82df3e7c059821d0212076a07fc3a30e11025e200846480e71c1c07f84ea80b718dc54a400580b6028400284bf0bb602c42ea80730c9a0da48a9856d0be501ce7cf83bf075d0166772829b1d8900962a9802510910016050800500b605fc0c09036800b028402d83a9097e00142ea82d2800b02c4050805b035e06c419b83a9097e0eac00280970b9210b426b8a010b021a2c1b38575117a07ec04c87cf00e600ac06b805901861d4c0b740ff8f02126c2a98f450c36125a04bc0a1097e175402d81b1035e025c117904502123b4a04bcf3b01421a64002869d097e152404c80fb01620ea4050828509ae28042c091d30336003407f835d08920c8c235855310920834012c2f508e900161d580b11eae028434c869d075212fc2a4805b03623cec0488337035e06742e48285085a03dc20c91d5004a007406b81091da641f41a7800502f61bbc3c581e3030e11848e983670aea0d740fd827500b2030c757873b09d63be412a852c80b30a0438a871b0dc21d8402c83d91dfe387c7738121012d0d3e2a480a1050a02c4423834f030e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c26d917b0c6618248bc8fbd004224b44ac891f12ca0794112832b054207440fb8ebb1d6e10bc75c839704fa2542010d17b0c0e18248bc86951f7a001401091311fe6051c01285a3021a0a240b987970d4e428c13e8ace82e7392c8a69032821b0adc367402595c62dbc9608549219a123a010c00522f213547de84db00422b8c5988b6f16160cac25881e503ee3aea010c00522f207dc01084db1f7a13542e19179001e45ec30385f9094a00943e48426804345e400281f722f6182426d84d50b863ef433480251f1a0b5c19b830306020434010802e804b00143348119004a0cdc0ca80e501190096304900b004a070c193905f051205cc41b8ace83af23d4484830b1255074600288f883730d5c09a400b8d26252c0058035037205143498699128a252c4828fcb0fc61e6c18692b5047a46fc4a141b9806a1a4c4a587b30015069e2d1861b064e4b9a08bc5b1022d064e0028144832310e426f82c0831f0a6417d418b856600120c4c64105f101461938050827b084c09e41738aa2152c567411d823a1c120b7c4d90069058e255850682af037c474407f8ef21aa43b2922709d2139c03f844282a31b3c488414580a2239c0a2861880a3135434a869311c645e4028414591a6037c47141258552049209ec26b0d0d03fe07f84dd0d2e1a6c30c80af095604f20a0c1410f1227542ac89d681ff1a7434d84c7060e411c25583e309ba03fc0d985070d2e11ac23d806711ce235c46e88e107d6238a07fc3e3098e1afc18390471e8212ac26e89bd136a18848e783b1013223641a98005064e019c31882cd080203fc4c28455137d05064e7827b139904f623d81b307f504d611a88128267186c901412d8256239c3ac8922825701cc47f832f11a504a6590802a824b0744168405191ca238446b88df00a2234a05dc79f0175045e285822902a100060008116803f000400f40ef800203ba08fc00107bd03f600080fc823700043f3410d80024032046c001011903fe00084ba81eb00047c340f38002466a076c001231503ae000825a81c3000482640db80020df2069c0011f250346000859e8193000430b40bb8b460382050c11502060c0c0a2408986020c0c1f4408385422442029c053099d01f63d7893a80e70cb439c40718c6a1904486404589ba011202dcd8d1b020b8c6b44055847a02ea029c237165d014630d8fa70fa61e4432f85a90aa20b6c1e8403f825e07ba01ec7db00f9000e14e8002806f0e6405040198c6a016a003c1430265000e19882ca800300dc0008051007e13ec517842d03c601343748049000e012c01e800300660d2c286850f17ee31dc6748d0d04060cfc29888a906c62cac3a692530d4a0484652400b8e520c32000c001007e05042358051033a00dc2ca86110016343419c8c910c52014c05f85e307a6034c19b80790d2a00644048ca5211608441368ccb18ee31ac383851705be095427686350ca2400c296909880a7000419c8629006e324490f80030706000401b80330c0a1654286850f0d3e123c19b8ca519961a3c65d844b030a0ca40038bf724620432005c037041204d2000c037188e0004028860b006e058c517842d03c601343748049000e012c01e8037000600cc5fb8c7719d2343408f8203067e14c430e86a4800300fc0288037000600cc1a58c47000213ec09e80531a1a0e0c1d683b3073205240689209085a01e460e81fb00162fdc020811f20b21742005c42d006e000c00592af19d1014e01b8c47000214342878ff10ae601c41ce8f0919221724961874903f6329463b812b00a600dc001837706fe33a467a83bb00162edc01c8bf680a700dc63b80431922000c0198f5280a300fc280803f0a1e1444279925708f6128a022c4c1015d00fe3058163006f00fc01b804d008e0ce408d83a909e100fe3148037095600fc0f1804d0096012430286110a1a143c4518a2f0b16222443f8881110a15349488b42807f014402283a9007d014601b850d0a1e207c40c880b101e014430d90a30c6e153423591fa807f00dc030805f00c601942cd861301060c6401f405184a6078c02680490a1a143c3fe88191016203c2a681f2808b00dc02381a6807f125400b4037895600dc01f86290526011201fc59b049a00fc01b84ab0c0a165431483a900a90116302859500a100fe10480370a1a143c845821d0af20e4492b403780a60ce4314808900a60324075807301e610641db803f01b649b415980450dd2000c01985e1243e0a0c6278ca919a23b44000812d006d036e13b85e101e9022603980c9076e1ba4029803f01d6106400180330c26001415980f305a201141238083011228cc1418ed1025a062c00380ed25462d6c66840c98c52036c075807300a6000c1a5815701e6106407f926d048e08643d881030a9e03241e1839e81ff09dc14980f58c260b4490f87ab025103ce19a805281b7001407580530c26055c06d808281d718a4075805301e609dc30985e1066a3e3442e8c53025103ae029807301d60cd442e40eb80060d2c92f80f30c26143428782d7066a314c3f988f911e623d4839854d000203ac5ed8c63024a32a2079c613000a03fc12382d680e720f4029c62900a612bc25585950b36184c28780f5033a03cc0b783d3083206040c283370632061c9178271006a13ac3c08f4502e61a541368fe51076) (ReplayFast.packedGroup 6 0x22a0d4c0170389069e00b828c82e7005c2064161802e17ca0a7c017052d052600b87ba809f005c0274141802e0fca054c017015104de00b82fe8223005c1f4410d802e1bf2085c017081d040e00b822c80f3005c1664065802e1492031c0171fb5018600b855680bf005c145404d802e0a42025c0170a85012600b853e8057005c0154047802e01e2022c2e305ce3bc200ec6690c96038200bc047009a005c1e5801d09b628041ba401d8096006e002801b09de18aa00bc0170096001431584ad002f005c025801b036641aa00dc4c90089005e500804b00c2017c03180650206001c00d88c7113e21cc46083270862005c449810b0966052c248857f0d59006e08180070036233c2d58879009a011c00e8f390822051c2c9401d8096135c268888b0e02226200dc04b000a040c003804d0092006c3de887d10c60bcc42f82150c423d9c433401b80960c9c08185a3003a006c085843102c1042e1e9804b082212bc26b92dd00d6067437b41039f7a280434f404b809618a440f404b8096208c50088150b56168c0818147021604343fd815f0ee21ffa086c103028e012c41180470fea029497a87ee8217208c257906b0366200c25987ff23e20bda081cf3b05ee012e02586951029012e02581030b8a1fba081c81913ba203c3c387f4813f191436a4095a1ea0e747e182170c9a16fc8a98401057e04dc03c8f9b08020afc09b90f50c9a16fc8a9839d1f86085c1f3807880d31a4c0034051837214ea021c4990ce9008611880d0801f18c411a813501a602a2003c69709aa00d426d91790d2a3ef400780211fa6001c0218069000a133c421805080d3001448e405191ee051417a83cd12ad010e0218007a2f2136c26a80211fa607dc34a800f099e45ec3048fbd021601a404a800708d611b40288a62812b45e426d86950ae600847e9800f1f7a277c20d8a9916d6123c71240079f7a136c34a84d522f2003c26780211fa645ec304810b00d207dc319800700a22a3c04f8a86800f45e426d84d500423f4c0fb81c10d2a45ec30486bf0d2e02540e583cf0156001c7c681010206107416185ea800f170c4e280068043008434a800f1f7a001448e800f25ee00140888695099e45e426a8043021a26ac57f8a1105ea0c941e641118d2a2582086c695001e133c2368043021a1a5400784cf0c363ef43e988430ce90436002879104fe23da021c0050d2a003c4854021a5ee1a5400784cf22f618cc304917909aa1a5c7de810b03ee010c010806900a2298c5478a8708da027e2d2854d026501468bc86950ae6133c26a805113562bfc57d832b03ca153475e4051a2f21a542b984cf08da027c0a080511e15027e1958eb71df607947ad406985122aac529899d159a16c40f2846d1609010e1cc8149000e3e32010c4db0d2a45ec319917909aa3ef44ef8adf15322c1c5b581e50b6204340d48534801f4bdc26a800f09b645ec319860922f21a5c34a8fbd0042010c03489a1135e278c33282a108da027c0c9810ba19a14ec82f83011eb1027e4ec89e30aa216a42b989d11e660d0c21e809e80d31354007917b0c6618248bc86950b4601a44eb8289135211b40858977028a0c9c783813304fa0502085d1a920da09fa034c5a309b645ec319917909aa1a54085899f029e1f543cd879f022216a4034414f8b4646cc0a241118a92406c0a0410b8b52168c2a8861b10da11c4236846f105220ac1e88fb91f4a07843ea90670f3e030c2e64043931e262c4c6810b10d9008626a917b0c6645e4010804315222a4c53085a30c3611b47d281330fa615243a28791150a433400281d680873ef426a917922f6053c2d684db0c66010c54e85a302e61f5408885490e8a2a248668005121905ce2d191b3121904463cd879f00d305cc29940439f7a13542e1917922f6181c0a785ad001e136c30485510086299c42d846d00d21f1c3cd879f03b6404489f834703ba0d7408884a50fa24a841e9845706a229d412a81a680d31f7430f806913ed076e2a8879b0f3e44fc0b9c5cd06ba0f4c252406988da0af42f284f71515010e2a885ad0b46186c1e88fa700d221b4021825503be1f4c13c846d08de39cc3c8884d0c4e45220a7c2891492295c1898a54804345e426a8fbd0042053c1448551256a07943cd87c722720f445578a071ece0af4568414f8042053c0b941a789623c8a0a7c4db004a0cac26a800f22f618cc30491790d2a076c420814f12b62c04002846d04fa123c792414f85420cac2d1814f034e150449588f50fa609f40f141db89b60094150832b09aa003c8bd86330c1245e434a833703b6168c0a781a70a8224ac47a87d320be078e23687910cba07b20edc95b16020014236905f1f1a3bbc247857302320b8c717417389b60094150832b09aa003c8bd863322f205cc0a386cf0e6a3fb439087d905d20bd42a08a39160207dc2368eb682e7136c01282a1065608a42d6917b0c66181c304917909aa12840b987d903c6041c08c82ef0e461c7c3868f6104ca02740cb833703b63e342d1814f034e23d20f1c025065608a42d6819b013a09943858f610a82076e4ad8317164d05ce150832b04521aac392826508420bba086c2a1065608a43cb879d1ec21aac39286cf04ca10cc177402585420cac11485ad258a154495a81e5028e320c3ce81070d56463c0cd402189aa)) (q (ReplayFast.packedGroup 6 0x11b425a909909ce13a407c90ff0cfe16cc070814481f3186c3f087910d0903c60e8806911fa119c28d40bb9e82002c0e880e30c3601a447e863501e2073447a821f1f4e21b42a887d509be02ea078cf4100160744071861b00d223f410a88ec81c712a447d40e1815a23a4196823911d5037634b800a8127248c488809312b903660788806818b199418f40bd8c3e07d2050c47f0141028e26a8034810b0c9c1a2406d91fe23a4192890e809f0ffc4b3402d8c0203e2010c635065e105c8d8400f805a00143188103010a013c0ca81af0042396c77e8e2b1e4e05ac6f7806d02c2013418081d51fd20924805811f034a003a036c3e1075a3c6c1ca81911e4100860168005010a013c0348195035e06cc0368f3b004237ec73480ad0e0e028c2e983e1075a39941ca84df1ccd028e18081591ca212c425a834c804300b40028085009e065403682b30042388c78680bd02c207ec18080a31dd102f61f083ad1e060e540c88f06809f061c26d804e80db12742698187009d0086184802d000a02141598f3b004219f40278187036602b433e80d10e0e0cc452584b31c6e0ce419b80d8809f3cec067819500da013a042c085018a060c067811901c604c420080dd074a01347f4802a80433cec01080cf032a01b426d804f877a1c4402783ac804f0a0c013867880430c240b58103000a00b479d8085030e008403380bd01f6043c1dd825100f2038207dcfe901f60ccc09e410f9e76061c01080bd0c62043c08f86d31bf207c486b874e823f034c0a4410f8c1203860568faa817b01a452c874f107d00860c3862b1e760214010846108d602f420580e0817b192c3268ae715ca0a24436858115c100860c383bb0c6202141288079023e0f1401080bd034d038603c80e0820700140168f3b018a180c30686690cd6307c66681a3197a0c240c38183036606bc6858103044e00341e0874e8207342c335860d0c0616746bb846908c60b0c19c851e81f73fa413381c081bb01dc23e8102817b02141e28101025100b60b280dd0306396c6fd802d05c204fa016c00502d204e4063818701ba39a40c1813f1bf601041598d33005a048407d843f0872398c73383bb0586107473281fb1cc202f40ad40fb9bf6396c15982f10242043c372872f1efe498c72780fb1c91056615981fb0602394409082e1031d04fe19b8e5081f7099c09e40dd82ca0cdc002816503060acc19c80fb01ba05640b6813f1df903760b78d2c8147037417081210f86028a06ccee301b23bda0b7c16d1c4505a60b7816905d605b4692416f9b6234cc07b809102ea05a20afc201036a0ad42158a5105f505666968d471a66355c06c8d4a82a3157489e407f87360f9c0234025866e3e32005c035014e136403f81450016245c0a88945086e0c344a18025120901fe03f80a78016029a03fd1770069002e850807f061a186c0a88945120a002c47882f502b20514878894302be252c0b7853c82bf05444a2830d00fe186c4a64159a0ca3f5497a8609031a435c34f4151806a135c4828695129605640a2807302a2250c0f2830d0a4615242a6827282a300d40a889050d2a252c0ac80730802190432682fd11e2057c3f087210f220c3487d84bd04fd057e4828695129601cc0a28435061905660de8151861a1a54398405f80be08bc126824901360754023413b8f221d2c31893110c2a1b2a041c3650cfd01fe00589488027186c04187dd0a92057c00981511e95004e30d80830fba15240af863908da196449f80131f4a1f4c3eb813b0ec6056403f40838c361f047e086a7010624fc85587a681073d7c49187bf0342186c32f8639085a1ea44aa850901061ada0d0c3f9086224fa0afc5a5203625520a8c1470c363e943e68fcf244e24fc0af8923116a4bdc0a88144800f068442580071261068634981a080ab1bcc02a41a1909624c20cfc00512710346068814482b30b7422140d181a2067c0ac40d183d6265c0688993096a077a0cfc1ef03d6265c4cf861b03260acc068899308da18e4413882509d2139c0ce819f03420f4c0f987d30f9a1d8c3c88f450cb21f741078387254607844cc8559133a007c34a89a30d060b842228c7e83c3209c0f58997133e07bc068899308da139c30d84e903e61f4c3c887dd070e067c0d088250c72196410786b10efe1f347a2851503be07847f2856683e7064c8518f67133107be0f58997133e186c0c980d113261e143c187910d4e1f748518549219a26620f5c4dd01a2019c0a241e786960d820efc0691345034606881598c522682068c0ff132e03444ce85a3133e186c3378473132a3e943e68f45035a001c4d140d181a21a744cb40d181a21a544d140d181a2265425981e712da07ac4cc81590fbe1a9c0ef41eb83ce25b44cf80d1132a12cc21690a30fa61f343c88f451fca450c2a491391301079e4cf86350c3603444ca837907ee12cc7b3899921461f347a284d71fca0a240f1c09523f105667f291df05110346204866b133e16e426584a1039a0a240ac8145000a260427a8999002e03420f0c3ef0881077e85e814483b702640324015802a122a0ebc0050a89013e20e804e8397130404ac371012907162d98ac080a313bc27e84ff09f2058a00bc01700a1003e00b800e8373005c22c4135802e04d2094c0170251022600b808880ab005c02a408b802e) (ReplayFast.packedGroup 6 0x37c23680fb03d900de008801505ca05a403681668023004401b80dd124500de008800b22aa05142d984c7123e18d40a4861b0ff21fdc81584ab208e24548e789190696169401b891d0ab20d841c0909f0bbe03c425b820b04f200fa02ec3e302c500de0708011806e247c0b2805d002a1f7c35387e10f220554008405d8fbe1a9c0a48f6700b9059633e8431122a029c34040119232406c2a4801082ab428c0a440a7a5ee04b2036c13f064a01b4144806902ca18d430f8431122a063c053870307c6411c2558007075a246425b81e6827f01a40b8406d85660554159852f034204fc0b2861f20ba07742e2814503ca01b20d0c61f0b460684846914883430acc0aac2f500d904fe09f81a30aa218d42d5815503421db400a814505ea195c84281c920b9068e09f85510c3e00540d0c67d02aa05c43b68ad883274144119824d013206cc7a6833b0e7a012a0c8c5c902e501ce03989668277259c856896306ea014428a804f12ce04a42d286210276108a0c7c4b3043d063630d8fa7258e14820c5d2d3219a0ee406840bd8c5a02f2030c1c700c1004e094801312cd060e20c850307b901be037852a82eb16741244143873a050c02341078c52041a0b9c629078d01b6314806c82e318a43c9416f8c522cf20b6c6291fed02be31480ae81b318a406c416b8c521b120b4c6291085059e31487e882cb18a47ee415b8c5207a20acc62913b1055e3148b4a82ab18a448741498c52248209fc62912b504f63148960826318a4575412f8c5228fa094c62912d1049e31489e6823f18a4583411d8c522a6208dc62913bd04563148b78821f18a459a410d8c522cb2084c12f0246359207cc62910d5025604a81cb1f8643d408a8163042e0442026c48309020132069c62900d221aa064c0d30562032204fc0f9013d03fe8aa80fe817b1e4438e9139211202f2083cb3d16f100ee33a86770bce17a42c2803b0629040e6f68deb09be37c207dc5490ab2433404140bf80d20dd205ac12f02a901de05a816700ee05c40b58e3f09be390a058c4d700d5019e033809389ae01a40d98093236e0dd2049c3390366038c0588069012a18a4002814501aa1a7c2c086610d160d742a48055025a1e4c04980710b663ed488b87df061e0a22049cff7012502c6034862909ae02c40bf81b301f502c619b80e3033602c47c6860905520aac08340b181c6066c19b81af036202fc05881010206041e055817282070aa40e740bf8672038c0d9869f066e402c081859903aa058405f84768207180c075869e81f740dc34f40f984ae391412e8d6e81c701a40c18185036640dc1ba40618b8e3ce4138845308ba08ec03040c181a218944e44083820e040c5468a890c6a186c0608a6d01062a1c48380e31eaa12cc07c40e3800a030453681470296431c52740c181062a1c06080e281f31a7453c40c18182297c26680f923e2293a07cc907064e020c5438a89004203cc4c440e38d2a2a32060c0fb151603e40818a8d120e12d431f884f10a22a2430d846d01c64264273909b0f220d7c06086550cb20e1c107800505664a8a081c0830d2a2a1a07dc0830d322a1a07cca7901061a745434083810601a4546408381f2020c3e689070c520422041c90702063d143ae810d14f22a2407d85ab0c6a3d440d684af14da020c527832f021e2622086c90702062a242618f450eba043c4c492a7149e18a4545861b0219043e86e84c5150904367d387d30f221f543cf85a30b5604340878a7915120bf40d984071509043e15391f3218e46bc536410d920e040e0818a8882132a2c1a391b32142293a081ca5f020612d413481078c522a2a081c67d14f21a6c05740fba4022a2207cc005120d01de1e9820509c6137c6df406f80ee01bc16a8047021a0422078d1c120ed038e3e987e1212d03560028014817704740c58716813f095c726408784660c7404f92eb0466092404381d50f463d34300861521f1021e97582330492021c11e90a11e9a45443008615055e3ebc015835525424bf429c85d50db1027e119831d25d6021c11e8f4d0c2a0abc282802b013e40e420a83b522d9027e153823302fe092407a92f5036e049c0c9409d8956007a039d139122100de0348922802b01a447e80bb11de005447680e3095a23ec43081d0802b135c04e801511ea10040f1401580d223f447480f1001602ec47784b3002a0d7404f80fb11d5005603488fd11d203ec03488fd017623bc078800b09663f943ef8fc10fc21c84474811523b6041c3f887f311d600540568fb305b20f2c06a80370dad005632084b3028a01cc0f282ef0bea0a9415180150bd90276078800b00d223f405d88ef0966025447a863d1fca03e43f288eb0d5223a404f835d05e611ac27383d307960274056814500e61db40f282630b9631fc47b409f9fca1f8c3cd878d013e077416c8144812b0dc404a82f281f7037c0e840f180a2038e07880e30c360742071c0f911d6038c47b80bb11de01a447e83ed1f4e23b43e68f4501f63edc47487b300e503ee03485a111f903e603488fd02ae0742071c0e30cce23ec05d88ef00d223f41f2869d0016003426b81d110c223b2071c0e301e318a447d40e38b720f948c386eb02360d2c2f185490bb23f4447940e18d3a002a05dc0bb11ee3d0400581d101c6186c03488fd0c6a1fc43f980f111da))) (q (q (ReplayFast.packedGroup 6 0x1a4004402182620c9c5514009a056066c03880ab010e0f141dd80211c5a39747918f1d0246002478a841f075637c40a88d588013021403880351e4606540478e2d1cba0cdc778803308da0e14091834b001200b46f881511ab203f41198f8d0085002619b8ef102720ce476d84790186082c02182b3001100ce09180bb03fa37c436e841f06723c5476d803304160f6a010c085006a06540cd80c700e2075c02084df1c4e395c19b843902463bb405d81fd02061b7c3738139083e1d0c3b78f1104be008419e8f1f00f201ba020c1d70a8a00d472c8e291e320cdc7778041096a12c408790c700960c9c77d40418242010405d81fd1bda1b8c20f83391e263b5c019837f018601b2043c0e7032201c2042c093032901c67938195036606540cd809300d2003c04382ed0a8901b61058fd680ab014400740399c4e3ad46c98ed500723bb200acf4d00d24284119800500da005403880550676092410d86150c02428411980f50492454495083550a4e14e41c880c5009901c6034806d002a01547a6833b0c0203e40dd83550a4e021407a406581a20a24558876d1491018e0f6837b02661f1c19385a50f36173c1444061836206bc08280430da63e340b086150556018405980650722018c1a4406180860b3c12280bc8087018400280230085018600280d500220c9409f404380d200140b880050022010c06a8623053e004403880a72341010e06a80a5000a244404386230022001c0218145015a437439f80612321029600284d7000d00de05290cc800700dc001409d813a000a082c2930005035e06b800280030004001401f803e000a077c0ef000503fe8298002807b00f400140fb8352000a079d1b7000503c60a68002816702cc00140ed8282000a075c661000503a6375800281cf160400140e184c2000a06ec0f3000503268c38002818b172483140bf81da000a05ec0eb000502e62f18002816b40dc00140a58ad2000a04bc56d000502562b580028117176c00140858baa000a03fc5b9000501d62da800280cf0f9400140538d2a000a026c69d0005012e26e88588077199408b4021871202d200ec067010d004e1118142800702fc001804b09560132001c01d0022007405f801314a61c0c144804b15c2000c00280210fbe1a9c851818b1599008600e80bf14a6012c5708fcb01fd007605f8013085a012c26e801d000611ec25584cf0076186c3d2800502960c9c88186310fa61f343eb90b10f223f3c37680f7010a05e40bb80b906be06ac378877d0972008407f4013809602fc26e8012809b428400280150325012e34b80be8077133c31a90d31535007605f8f410d2e137400e80af1271007600e803b2142067a00ec03b156e007400183271271007601d801d0f9a22d449c803b156e000c193804b22ee1a32025c0530077100c05f401d80063a7458f801d00963d9c7b2901b043a013403a857b0b7e00ea026cf6503a6411c80d821d06b60f2403f808b01320eba025d01b1eca0874025857b0b7e00747b3803b81ea00ea025cf67003a0d6c80d8f6500ea0e6c1d781051f02039c1228321007500767b3801d08023d9480d821d06b618b40258427009a1824326857b00ea3e0418d404d86b61004316804b084e476c336901b1bfe025c03a90630a7203d2025cf652036157c3a3401da0aa0dd480d8f650c5a0d6c00e804b086e1d1a025c40120fe109c0b986690c96032200ec04b20aa3d9480d821d06b618b42bd8767058e00741ba404ba0aa10dc1ba4003809a000c33e837480071a5c08a84cf02de000c09e8697022a001408e90bf0662046a001c04b0982014479380bd0006056c0264003895e1a5c08a84cf000618247a6816e8007012c2678697022a024c08e816f012a3d2414381b9023604bc7e590150005012e08e804b009b01a408a404b8096047c05e810d009a055c052811b0662190c3bc813d000a19c486340a5809642fc052404d8cfa137402640bd809622ec052c00502790136057813c809701a408384ce804701a400ac29306ea01341418145051e0ce40118007002204b43d281710986168c0b18e73002a0284088402385260dd4026817300aa3d34011804a810f024c00340738d920f6200cc16b0c360a2400c8b470e1e4682036c339010d00ae0c1850506720cdc002916d072a0e3c0368413239a3e34155802a80db044c7c6404f9e960604815403b800a001a00bc14b15aa3e8401d4013815e001e003804f0d3a002c00b80690025013e0348017009e04ec7b38954809f005c034896312ce04a4008801502da03a43e9806d009e02f4488406d80d2005c0948011002a03a43e9879100e500ae7f481db0055005e00892f7028a005c036890d014a051c02880c5228224ea062c06d121a004497b8145065e18fc2d98fb50fbe01a40b8830f002a1f841fc8f6712a2142431080c480db01a40b8861b0022037c00b81b325ee0514197863f0b663ed43ef830f002a1f843c887e30f3e014434e87a50b4603ec2639156802f005c00892f7028a0cbc31f85b31f6a1f7c0348171061e005414986a7006e00fe851808301be254201bd0cd0a7607648e2856f06ae08d40a78136802f002c25a863f00224bdc0a2832f0b663ed43ef86a70fc21e443f1879f00d200dc0b887a50b4600fc851895103b2005c080824a802f005c115403f8c7e) (ReplayFast.packedGroup 5 0x15c03b80b90136004a004c0430da61674008823502c20cdc0308f8d015218544184003801e014400183370015000e00880d7000a431c008800f00061064005801d01c6014c00b80ef0aa6002200bc003001e002c0488005218e004420c801d01c604e40ce805301ee005c0bd86ef0fb2002488180ef01b1005e00290c7002200740718053002e004407780d90011005e00290c70022007404981b101c6014c30d8327005a005c1d4819d000a004407781250132012401e804b21363afc71a804514b1005e193861b002211b45588a49009e03ec0778021154e03442d283310311002e00290c7001e000c003819502320014080801101ae01fc1d2813501f9000e0078011013a000c00880d68007013c09c80cd012601ac00290c700560ce4008818701fe003c0c283a901f6008c07880eb066e0d742a480330eb622f4005855301b20204031846d0006019419380171001002e008803900b201ec0058385013e00646c08d8d1b0e35f402d810902bd006605b8072801f006c00c81390672003c0c38093019a004403f806701d203ac2f880f100664c12007c01901c6003c0cd40198032004400f800f032d008e0088052803700440644019809a004606981b301a6006c008819700220154069401181a61a5c26e80af0022034c23d84c102fa0172008c0d308f6034c0d984c10332058a005c0d1064e049c88b8158800f028c186816b0c36002c5648a4d00d6001c290818d0e0e43741444007861a002c56480b100d6293408280f301d6019c84e80c10a921db4003400b81f20c340b58327006a135c81591030f9a3f3c45a800b0742032a005c03509ae03cc383400782d6001c1938288800f006453d82a10511000e5588a69065626c2000c02300a6000400a8170800301040038015008618c4023800b01260284000805f004e054a000c023000212cc0088043020a05140e287df00061a9c01f4007802a0004008807d099a010c0088023020a00047f4810b005200dc001803b01be001c484403b800225647bd8950806f008c06e812a805319ac31880750f423d5c155815d017e0dba003c0110002037c0218f7b2562020a000c02300a60054021802912ba008c01b8955004604140218fe900522574003864d00ea00ec2a4808b106e03840e181750cf2036c000836e807700a44ae90f5000d00a60118105002a010c0018015002214bc4b3861b00d224fc32f8955156a16947948679028a244401d92c1054212240144069894e3da479f8006808f0134011c0690046010600a8006804703e402084c3012611ec0b1802301120cea020c015008500ce04b8095008d00b631a916a8013)) (q (ReplayFast.packedGroup 2 0x13400f80070cf60cec18180ed001a02f2004c011000a013400f902a800b000c0bf8011030202d2001c011009a0024007866d0086183c002800300490016008800b000a431c0098067001a001a009c009001f004405e400b8022007a004c011020a16642ce8003002a010c004804d019e00bc00f80070752) (q (ReplayFast.packedGroup 1 0x54008800500860414001833b0cf60c0c02680ed000e007c00680090016166404680e5049609141d783b104de00c420a81be801700440028043020a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29443 : (runProg 6 (evenMask 217) (s29443,get4 s29443 0) p29443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h91 h94 h95 h96 h102 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s29443 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4023 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z5335,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6238,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7198 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z182 1),Z4600,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5492 u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2279 106),(R Z6454 u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3233 u64 64),(R (R Z7449 u46 46) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4804 u78 78) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1431 96),Z5809,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u128 Z2497 128),(R Z6674 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3493,(R Z7754 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z735 79),(R Z5208 u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z6962 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4046 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z5395,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2183 106),Z6282,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2951 57),(R Z7252 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4662 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),(R Z5508 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u101 101),Z6512,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3317,(R Z7525 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z554 4),(R Z4824 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1499 u95 95),Z5826,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2600,Z6740,Z2600,Z2600⟩,⟨Z3575,(R (R Z7787 u46 46) u95 95),Z3575,Z3575⟩⟩,⟨⟨Z773,Z5233,Z773,Z773⟩,⟨(R u53 Z1888 53),Z6030,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z7042,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4290,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),Z5414,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2210,Z6328,Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R Z7303 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4716,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1312,Z5567,Z1312,Z1312⟩,⟨(R u103 Z2432 103),(R Z6562 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3376,(R Z7627 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z590 68),(R Z4883 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1666 1),Z5843,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6790,Z2659,Z2659⟩,Z3632⟩,⟨⟨Z859,Z5293,Z859,Z859⟩,⟨(R u103 Z2020 103),Z6114,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2845 117),(R Z7078 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4392,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R Z5476 u91 91),Z1151,Z1151⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7373 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4780 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1347,Z5583,Z1347,Z1347⟩,⟨Z2461,Z6622,Z2461,Z2461⟩,⟨Z3425,(R Z7678 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u78 78),(R Z4899 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1788 u39 39),Z5859,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2681,(R Z6892 u95 95),Z2681,Z2681⟩,Z3696⟩,⟨⟨Z926,Z5309,Z926,Z926⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6176,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u128 Z2905 128),(R (R Z7128 u94 94) u95 95),(R u128 Z2905 128),(R u128 Z2905 128)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4027 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z5339,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2121 121),Z6252,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),(R Z7217 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4612 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1215,(R (R Z5496 u91 91) u124 124),Z1215,Z1215⟩,⟨Z2313,Z6466,Z2313,Z2313⟩,⟨(R u128 Z3242 128),(R Z7470 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4808 u78 78) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1450,Z5813,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6690 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R Z7760 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R Z5216 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4217,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5401,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2187 106),Z6298,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7260 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z321 79),Z4676,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1270 121),Z5554,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2380 106),Z6526,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3337,(R Z7578 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z561 4),(R Z4870 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1519,Z5831,Z1519,Z1519⟩,⟨(R Z2608 u118 118),Z6746,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3582,(R (R Z7792 u46 46) u95 95),Z3582,Z3582⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5280,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u102 Z1965 102),Z6058,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2807 53),(R Z7049 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z5422 u91 91),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z2217,(R Z6336 u46 46),Z2217,Z2217⟩,⟨(R u121 Z3036 121),(R Z7328 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4722 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z5571,Z1328,Z1328⟩,⟨(R u79 Z2437 79),(R Z6584 u95 95),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3385,(R Z7645 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4887 u78 78),Z606,Z606⟩,⟨(R Z1706 u101 101),(R Z5847 u124 124),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2666,(R Z6829 u94 94),Z2666,Z2666⟩,Z3639⟩,⟨⟨(R Z887 u22 22),Z5297,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6134 u95 95),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2859,Z7089,Z2859,Z2859⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4401,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R Z5480 u91 91),Z1167,Z1167⟩,⟨Z2241,(R Z6410 u94 94),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7392 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4784 u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,(R Z5793 u124 124),Z1363,Z1363⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6638 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3443,(R (R Z7693 u46 46) u94 94),Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z4903 u78 78),Z657,Z657⟩,⟨Z1799,(R Z5863 u124 124),Z1799,Z1799⟩,⟨Z2693,(R Z6908 u95 95),Z2693,Z2693⟩,Z3726⟩,⟨⟨Z940,(R Z5313 u91 91),Z940,Z940⟩,⟨(R u103 Z2061 103),(R Z6196 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2918 57),(R Z7135 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4034 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z5386,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2128 121),(R Z6260 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R Z7228 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,Z4632,Z228,Z228⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5500 u91 91) u124 124),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2320 u46 46),(R Z6478 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3293 128),(R Z7483 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4812 u78 78) u91 91),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1470,Z5817,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6718,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3545,(R Z7770 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5221 u91 91),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1854 68),(R Z5994 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R (R Z6997 u46 46) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4239,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5405 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2191,(R Z6310 u94 94),Z2191,Z2191⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7275,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4690,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z5558,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2402,(R Z6542 u94 94),Z2402,Z2402⟩,⟨Z3352,(R (R Z7593 u46 46) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),(R Z4875 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R Z5835 u124 124),Z1571,Z1571⟩,⟨Z2623,(R Z6769 u94 94),Z2623,Z2623⟩,⟨Z3589,(R Z7843 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5284,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u118 118),Z6074,(R (R u102 (R Z1974 u101 101) 102) u118 118),(R (R u102 (R Z1974 u101 101) 102) u118 118)⟩,⟨(R u53 Z2819 53),(R Z7064 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4347 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z5426 u91 91),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨Z3067,(R Z7349 u46 46),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z373 68),(R Z4768 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1336 u94 94),Z5575,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6594 u95 95),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3412,(R Z7649 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4891 u78 78) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5851 u124 124),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2671,(R (R Z6844 u46 46) u94 94),Z2671,Z2671⟩,Z3645⟩,⟨⟨(R u86 Z895 86),Z5301,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6146,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2884 u64 64),Z7107,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4406,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1179 u95 95),(R Z5484 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2261,Z6426,Z2261,Z2261⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7424 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4792 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z5798,Z1394,Z1394⟩,⟨Z2485,Z6654,Z2485,Z2485⟩,⟨Z3469,(R Z7702 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z664,Z5200,Z664,Z664⟩,⟨(R u103 Z1808 103),(R Z5867 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2705,(R Z6923 u95 95),Z2705,Z2705⟩,Z3733⟩,⟨⟨(R Z964 u91 91),(R Z5322 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2066 103),Z6210,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2926 57),(R Z7142 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4040 u78 78) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z5390,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2175 106),Z6272,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2946,(R (R Z7248 u94 94) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u102 (R u86 Z264 86) 102),Z4644,(R u102 (R u86 Z264 86) 102),(R u102 (R u86 Z264 86) 102)⟩,⟨(R u96 Z1228 96),(R Z5504 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2342 u101 101),(R Z6494 u94 94),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7501,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4820 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5821,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2579,Z6733,Z2579,Z2579⟩,⟨Z3550,(R Z7782 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5229,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1862 68),Z6010,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z7023 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4248,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5410,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2196,Z6320,Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z7290,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4708,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5563 u124 124),Z1302,Z1302⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6552 u94 94),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3359,(R (R Z7601 u46 46) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z583 68),(R Z4879 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5839,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2645,(R Z6784 u95 95),Z2645,Z2645⟩,Z3595⟩,⟨⟨(R u65 Z843 65),Z5288,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2009 103),Z6094,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7072 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4362 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,(R Z5430 u91 91),Z1137,Z1137⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨(R Z3075 u64 64),(R Z7365 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4776 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),Z5579,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u79 Z2446 79),Z6610,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3418,(R (R Z7656 u46 46) u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4895 u78 78) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5855,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2677,(R Z6853 u95 95),Z2677,Z2677⟩,Z3689⟩,⟨⟨(R u86 Z908 86),Z5305,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6160,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2895,Z7120,Z2895,Z2895⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4416,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1192,(R Z5488 u91 91),Z1192,Z1192⟩,⟨(R Z2268 u42 42),Z6438,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3183 u46 46),(R Z7440 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z461,(R (R Z4796 u78 78) u124 124),Z461,Z461⟩,⟨Z1404,Z5802,Z1404,Z1404⟩,⟨(R u128 Z2492 128),Z6662,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3475,(R (R Z7735 u94 94) u95 95),Z3475,Z3475⟩⟩,⟨⟨(R Z677 u46 46),Z5204,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1825 4),Z5871,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u124 124),Z6940,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3739⟩,⟨⟨(R Z969 u91 91),(R Z5326 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R Z7167 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3995 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4024 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z5336,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6242,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2935 121),Z7200,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4602,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5493 u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2281 106),(R Z6455 u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3234 u64 64),(R Z7450 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4805 u78 78) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1432 96),Z5810,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2498,Z6678,Z2498,Z2498⟩,⟨Z3495,(R (R Z7755 u46 46) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z736 79),(R Z5213 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z6967 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5396,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2184 106),Z6284,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2953 57),(R (R Z7253 u46 46) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4664 u124 124),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1250 57),Z5551,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2375 106),Z6514,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3319,(R (R Z7527 u46 46) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z555 4),(R Z4825 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,Z5828,Z1506,Z1506⟩,⟨Z2601,Z6742,Z2601,Z2601⟩,⟨Z3577,(R Z7788 u95 95),Z3577,Z3577⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5234,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1891 53),Z6042,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R Z7043 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5415 u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2212,Z6330,Z2212,Z2212⟩,⟨(R u57 Z3013 57),Z7304,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4718,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5568,Z1316,Z1316⟩,⟨(R u79 Z2434 79),(R Z6570 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3378,(R Z7633 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z592 68),(R Z4884 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1668 1),(R Z5844 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,(R Z6809 u95 95),Z2660,Z2660⟩,Z3633⟩,⟨⟨Z864,Z5294,Z864,Z864⟩,⟨(R u103 Z2021 103),Z6118,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7079,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4396,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1154,(R Z5477 u91 91),Z1154,Z1154⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7379 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4781 u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5584 u124 124),Z1349,Z1349⟩,⟨Z2463,Z6630,Z2463,Z2463⟩,⟨Z3427,(R Z7682 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4900 u78 78),Z653,Z653⟩,⟨Z1789,(R Z5860 u124 124),Z1789,Z1789⟩,⟨Z2683,(R Z6897 u46 46),Z2683,Z2683⟩,Z3719⟩,⟨⟨Z928,(R Z5310 u124 124),Z928,Z928⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6182,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z2908 u118 118),(R Z7131 u94 94),(R Z2908 u118 118),(R Z2908 u118 118)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4028 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z5382,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2123 121),(R Z6254 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z7220,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4616,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z5497 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2316 u46 46),Z6470,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3243 128),Z7472,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4809 u78 78) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1453,(R Z5814 u124 124),Z1453,Z1453⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6692 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7761 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z5217 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z6978 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),Z5402,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2188 106),Z6302,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2979 121),(R (R Z7261 u46 46) u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4678,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u121 Z1271 121),Z5555,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6534 u94 94) u95 95),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z563 4),(R Z4871 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,(R Z5832 u124 124),Z1564,Z1564⟩,⟨(R Z2609 u118 118),(R Z6754 u94 94),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3583,(R Z7827 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5281,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u102 Z1968 102),(R Z6062 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2808 53),Z7053,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4313 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5423 u91 91),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2220,Z6338,Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7333 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4726 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,Z5572,Z1329,Z1329⟩,⟨(R u103 Z2438 103),(R (R Z6586 u46 46) u95 95),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3386,(R Z7646 u94 94),Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4888 u78 78),Z609,Z609⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨Z2667,(R Z6835 u46 46),Z2667,Z2667⟩,Z3641⟩,⟨⟨Z888,Z5298,Z888,Z888⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6136 u95 95),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2878,(R Z7097 u94 94),Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4402,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1176 u95 95),(R Z5481 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2242,(R Z6414 u95 95),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7393 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4785 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,Z5794,Z1364,Z1364⟩,⟨(R (R Z2478 u46 46) u64 64),Z6642,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3446,(R Z7695 u94 94),Z3446,Z3446⟩⟩,⟨⟨Z658,(R Z5193 u91 91),Z658,Z658⟩,⟨(R u103 Z1802 103),Z5864,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2698,Z6914,Z2698,Z2698⟩,Z3727⟩,⟨⟨Z941,(R Z5318 u91 91),Z941,Z941⟩,⟨(R u103 Z2062 103),(R Z6200 u95 95),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2920 57),(R Z7139 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4035 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R Z5387 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2163 106),Z6262,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),Z7235,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z250 u38 38),Z4636,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5501 u91 91),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2322,Z6482,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7484 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4817 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1471,Z5818,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6722 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3546,(R Z7771 u95 95),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z753 79),Z5226,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7003 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4245,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5407,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2193,(R Z6312 u94 94),Z2193,Z2193⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z339 4),Z4694,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5559,Z1288,Z1288⟩,⟨Z2404,(R Z6546 u94 94),Z2404,Z2404⟩,⟨Z3353,(R Z7594 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),(R Z4876 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),(R Z5836 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z6775 u46 46),Z2634,Z2634⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5285,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u118 118),Z6078,(R (R u102 (R Z1975 u101 101) 102) u118 118),(R (R u102 (R Z1975 u101 101) 102) u118 118)⟩,⟨(R u53 Z2821 53),Z7068,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4354 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z5427 u91 91),Z1129,Z1129⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z3072,(R Z7356 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4769 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1337 u94 94),Z5576,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u79 Z2443 79),Z6602,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3413,(R Z7650 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z622 u15 15),(R Z4892 u78 78),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5852,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2672,(R Z6845 u94 94),Z2672,Z2672⟩,Z3647⟩,⟨⟨(R u86 Z897 86),Z5302,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2030,Z6148,Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R Z7108 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4408,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1180 u95 95),(R (R Z5485 u91 91) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2264 u42 42),Z6428,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3180 u64 64),Z7428,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4793 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1396,(R Z5799 u124 124),Z1396,Z1396⟩,⟨(R u128 Z2486 128),Z6656,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,(R Z7719 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z666,Z5201,Z666,Z666⟩,⟨Z1815,Z5868,Z1815,Z1815⟩,⟨(R Z2713 u124 124),(R Z6928 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3735⟩,⟨⟨Z966,(R Z5323 u91 91),Z966,Z966⟩,⟨(R u102 Z2068 102),Z6212,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2927 57),Z7160,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4041 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5392,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2176 106),Z6274,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2947 57),(R Z7249 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 (R u86 Z270 86) 102),Z4646,(R u102 (R u86 Z270 86) 102),(R u102 (R u86 Z270 86) 102)⟩,⟨Z1235,(R Z5505 u91 91),Z1235,Z1235⟩,⟨Z2344,(R Z6496 u94 94),Z2344,Z2344⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7502 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z546,(R Z4821 u78 78),Z546,Z546⟩,⟨(R (R Z1496 u94 94) u95 95),Z5822,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2581,Z6736,Z2581,Z2581⟩,⟨Z3551,(R (R Z7783 u46 46) u95 95),Z3551,Z3551⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5230,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1863 68),(R Z6014 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z7027 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4250,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z5411,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z7297 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4710 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,Z5564,Z1305,Z1305⟩,⟨Z2428,(R (R Z6554 u46 46) u94 94),Z2428,Z2428⟩,⟨Z3372,(R Z7602 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4880 u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z5840 u124 124),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2647,Z6787,Z2647,Z2647⟩,Z3596⟩,⟨⟨(R u65 Z845 65),(R Z5289 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2010 103),Z6106,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2836 117),(R Z7073 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4364 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1141,(R Z5473 u91 91),Z1141,Z1141⟩,⟨Z2234,Z6374,Z2234,Z2234⟩,⟨(R Z3077 u64 64),(R (R Z7366 u46 46) u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4777 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,Z5580,Z1343,Z1343⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6614 u46 46),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3420,(R Z7657 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z639 79),(R Z4896 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5856,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2678,(R Z6874 u46 46),Z2678,Z2678⟩,Z3691⟩,⟨⟨Z914,Z5306,Z914,Z914⟩,⟨(R (R Z2054 u38 38) u39 39),Z6162,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u128 Z2902 128),Z7122,(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3880⟩⟩,⟨⟨⟨Z175,Z4418,Z175,Z175⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5489 u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2269 106),Z6442,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R Z7444 u94 94) u95 95),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4797 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1415 u32 32),Z5803,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2493,Z6664,Z2493,Z2493⟩,⟨Z3488,(R (R Z7736 u94 94) u95 95),Z3488,Z3488⟩⟩,⟨⟨(R Z678 u46 46),(R Z5205 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1827 4),(R Z5872 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2717 u124 124),(R Z6942 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3741⟩,⟨⟨Z970,Z5331,Z970,Z970⟩,⟨(R u57 Z2099 57),Z6224,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2931 121),(R Z7184 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4025 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z5337 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6246,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),Z7204,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4604,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1212 86),(R Z5494 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2293 u124 124),(R Z6456 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3235 u64 64),(R (R Z7457 u46 46) u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4806 u78 78) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5811 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u128 Z2499 128),Z6680,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3498,(R Z7756 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z738 79),(R Z5214 u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z6972 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4197,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5399,Z1018,Z1018⟩,⟨(R u106 Z2185 106),Z6286,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2955 57),(R Z7255 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4672,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u57 Z1251 57),Z5552,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2376 102),(R Z6518 u46 46),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3323,(R Z7568 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z557 4),(R Z4868 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,(R Z5829 u124 124),Z1507,Z1507⟩,⟨Z2602,(R Z6744 u46 46),Z2602,Z2602⟩,⟨Z3579,(R Z7789 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R Z780 u15 15),Z5277,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u102 Z1961 102),Z6050,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2758 53),Z7045,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5416 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2214,Z6332,Z2214,Z2214⟩,⟨(R u57 Z3014 57),Z7320,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4719,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R Z5569 u124 124),Z1317,Z1317⟩,⟨(R u103 Z2435 103),(R Z6578 u95 95),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3382,(R (R Z7643 u94 94) u95 95),Z3382,Z3382⟩⟩,⟨⟨Z595,(R Z4885 u78 78),Z595,Z595⟩,⟨(R u65 Z1689 65),Z5845,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6819 u94 94),Z2661,Z2661⟩,Z3635⟩,⟨⟨Z879,(R Z5295 u124 124),Z879,Z879⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2847 117),Z7083,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4398,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z5478 u91 91) u124 124),Z1155,Z1155⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7384 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R Z5585 u124 124),Z1352,Z1352⟩,⟨Z2472,Z6632,Z2472,Z2472⟩,⟨Z3428,(R (R Z7688 u94 94) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z4901 u78 78) u124 124),Z654,Z654⟩,⟨(R Z1790 u39 39),(R Z5861 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2684,Z6906,Z2684,Z2684⟩,Z3722⟩,⟨⟨Z935,(R Z5311 u124 124),Z935,Z935⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6186,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u57 Z2914 57),(R (R Z7133 u46 46) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z5383,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2125 121),(R Z6256 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),Z7221,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4626,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),(R Z5498 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2318 u46 46),Z6472,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3245 128),(R Z7475 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z517,(R (R (R Z4810 u78 78) u91 91) u124 124),Z517,Z517⟩,⟨Z1455,(R Z5815 u124 124),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,(R (R Z7763 u46 46) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5219 u91 91) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1851 68),Z5986,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z6983 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4224,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),Z5403,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,Z6304,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7262 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4682 u124 124),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 Z1279 121),(R Z5556 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6536 u94 94) u95 95),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3341,(R (R Z7588 u94 94) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4873 u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,Z5833,Z1566,Z1566⟩,⟨(R Z2611 u118 118),(R Z6760 u46 46),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3585,(R Z7833 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R Z784 u32 32),(R Z5282 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),(R Z6066 u95 95),(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,⟨(R u53 Z2810 53),(R Z7058 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4333 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z5424 u91 91),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨Z2221,Z6340,Z2221,Z2221⟩,⟨(R u121 Z3039 121),(R Z7334 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,Z5573,Z1334,Z1334⟩,⟨(R u79 Z2440 79),(R (R Z6588 u46 46) u95 95),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3388,(R Z7647 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4889 u78 78),Z618,Z618⟩,⟨(R (R Z1734 u38 38) u42 42),Z5849,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2668,(R (R Z6839 u94 94) u95 95),Z2668,Z2668⟩,Z3642⟩,⟨⟨(R Z890 u22 22),Z5299,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6138,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R Z2880 u64 64),(R Z7098 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4403,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1177 u95 95),(R Z5482 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2248,Z6418,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7400,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4790 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1365,Z5795,Z1365,Z1365⟩,⟨(R (R Z2480 u46 46) u64 64),Z6644,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3456,(R Z7699 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z660,Z5194,Z660,Z660⟩,⟨(R u103 Z1803 103),Z5865,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2699,Z6919,Z2699,Z2699⟩,Z3729⟩,⟨⟨Z944,(R Z5319 u91 91),Z944,Z944⟩,⟨(R u103 Z2064 103),Z6202,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2921 57),(R Z7140 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z5388,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2173 106),Z6266,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R Z7238 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z251 u22 22) u38 38),Z4641,(R (R Z251 u22 22) u38 38),(R (R Z251 u22 22) u38 38)⟩,⟨(R u86 Z1224 86),(R Z5502 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2325,Z6484,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7486,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4818 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1472,Z5819,Z1472,Z1472⟩,⟨Z2560,(R Z6727 u46 46),Z2560,Z2560⟩,⟨Z3547,(R Z7773 u95 95),Z3547,Z3547⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5227,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z7004 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4246,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5408,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2194,(R Z6314 u95 95),Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z7284,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4696,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,Z5561,Z1299,Z1299⟩,⟨Z2407,(R Z6548 u94 94),Z2407,Z2407⟩,⟨Z3355,(R Z7599 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z580 68),(R Z4877 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5837,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2635,Z6781,Z2635,Z2635⟩,⟨Z3593,(R Z7849 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6082,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u117 Z2833 117),Z7070,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4355 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R (R Z5428 u91 91) u124 124),Z1134,Z1134⟩,⟨Z2225,(R Z6362 u94 94),Z2225,Z2225⟩,⟨(R Z3073 u64 64),(R (R Z7358 u46 46) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4770 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z5577,Z1338,Z1338⟩,⟨(R u103 Z2444 103),Z6606,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3415,(R Z7654 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R Z623 u15 15),(R Z4893 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u102 Z1744 102),Z5853,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2673,(R Z6846 u94 94),Z2673,Z2673⟩,Z3649⟩,⟨⟨(R u86 Z901 86),Z5303,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6150,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u128 Z2890 128),(R Z7114 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4410 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1181 u95 95),(R Z5486 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2266 u42 42),Z6430,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7430 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z436,(R Z4794 u78 78),Z436,Z436⟩,⟨Z1398,Z5800,Z1398,Z1398⟩,⟨Z2487,(R Z6658 u46 46),Z2487,Z2487⟩,⟨Z3471,(R Z7723 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z669,Z5202,Z669,Z669⟩,⟨Z1818,(R Z5869 u124 124),Z1818,Z1818⟩,⟨(R Z2714 u124 124),Z6933,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3737⟩,⟨⟨(R Z967 u91 91),(R (R Z5324 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z2072 102),Z6214,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2928 57),(R Z7163 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4043 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5393,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2177 106),(R Z6278 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),(R Z7250 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z281,Z4649,Z281,Z281⟩,⟨(R u57 Z1239 57),(R (R Z5506 u91 91) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u101 101),Z6502,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7512 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4822 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5823,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2582,(R Z6738 u94 94),Z2582,Z2582⟩,⟨Z3566,(R Z7784 u95 95),Z3566,Z3566⟩⟩,⟨⟨Z758,Z5231,Z758,Z758⟩,⟨(R u68 Z1864 68),Z6018,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R Z7031 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3792⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z5412 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2200,Z6324,Z2200,Z2200⟩,⟨(R u57 Z3010 57),Z7301,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4712 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5565,Z1310,Z1310⟩,⟨(R u103 Z2429 103),(R (R Z6556 u46 46) u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3373,(R Z7603 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z587 68),(R Z4881 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2648,Z6788,Z2648,Z2648⟩,Z3613⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2012 103),Z6110,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2843 117),Z7076,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4368 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z5474 u91 91),Z1146,Z1146⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z7367 u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4778 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1344,(R Z5581 u124 124),Z1344,Z1344⟩,⟨Z2454,Z6618,Z2454,Z2454⟩,⟨Z3422,Z7662,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z640 79),(R Z4897 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1765,(R Z5857 u124 124),Z1765,Z1765⟩,⟨Z2679,(R Z6878 u46 46),Z2679,Z2679⟩,Z3692⟩,⟨⟨Z917,(R Z5307 u124 124),Z917,Z917⟩,⟨(R Z2055 u39 39),Z6172,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2903 128),(R Z7124 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4420,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5490 u91 91),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u106 Z2270 106),Z6450,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,(R Z7447 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z464 u42 42),(R Z4798 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1419 u32 32),Z5806,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u128 Z2494 128),Z6666,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3489,(R (R (R Z7737 u46 46) u94 94) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z732 79),Z5206,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u124 124),(R Z6950 u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3750⟩,⟨⟨(R u4 Z973 4),Z5332,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z5338,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6250,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),(R Z7205 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4607,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z5495 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2295,Z6462,Z2295,Z2295⟩,⟨Z3237,Z7466,Z3237,Z3237⟩⟩,⟨⟨Z493,(R (R Z4807 u78 78) u91 91),Z493,Z493⟩,⟨Z1447,Z5812,Z1447,Z1447⟩,⟨Z2502,Z6682,Z2502,Z2502⟩,⟨Z3501,(R (R Z7759 u46 46) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z740 79),(R Z5215 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z6973 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5400 u124 124),Z1023,Z1023⟩,⟨(R u106 Z2186 106),Z6294,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2977 121),(R Z7259 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4674,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u121 Z1268 121),Z5553,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6524,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3331,(R Z7574 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),(R Z4869 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1510,Z5830,Z1510,Z1510⟩,⟨(R Z2607 u118 118),Z6745,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3581,(R (R Z7791 u46 46) u95 95),Z3581,Z3581⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5278,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u102 Z1963 102),Z6054,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2806,Z7048,Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4306,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1114 86),Z5417,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2216,(R Z6334 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7323 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4720,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,Z5570,Z1322,Z1322⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6580 u95 95),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3384,(R Z7644 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R Z4886 u78 78) u124 124),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5846,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6825 u46 46),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R Z885 u22 22),Z5296,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z2023 103),(R Z6130 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7087,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4400,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R Z5479 u91 91),Z1161,Z1161⟩,⟨Z2240,Z6406,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7388 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4783 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5586,Z1358,Z1358⟩,⟨(R (R Z2475 u46 46) u64 64),Z6634,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,(R Z7691 u94 94),Z3430,Z3430⟩⟩,⟨⟨Z655,(R (R Z4902 u78 78) u124 124),Z655,Z655⟩,⟨(R u103 Z1796 103),Z5862,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2689,(R Z6907 u94 94),Z2689,Z2689⟩,Z3725⟩,⟨⟨Z938,Z5312,Z938,Z938⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z6194 u94 94),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u57 Z2917 57),(R Z7134 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z5385,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2126 121),(R Z6258 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),Z7224,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z225 u101 101),Z4628,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5499 u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2319 u46 46),Z6474,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3263 u95 95),(R Z7479 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4811 u78 78) u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1469,Z5816,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6702,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3543,(R (R Z7764 u46 46) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z749 79),(R Z5220 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1853 68),(R Z5990 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R (R Z6992 u94 94) u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4238,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5404,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2190,Z6306,Z2190,Z2190⟩,⟨(R u121 Z2981 121),(R Z7263 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6538 u94 94),Z2401,Z2401⟩,⟨Z3351,(R Z7591 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),(R Z4874 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,Z5834,Z1568,Z1568⟩,⟨Z2613,Z6764,Z2613,Z2613⟩,⟨Z3586,(R Z7837 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5283,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),Z6070,(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,⟨(R u53 Z2817 53),Z7062,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4345 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5425 u91 91),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2222,Z6342,Z2222,Z2222⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7339 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1335 u94 94),(R Z5574 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u103 Z2441 103),(R Z6592 u95 95),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3390,(R (R Z7648 u46 46) u94 94),Z3390,Z3390⟩⟩,⟨⟨Z619,(R Z4890 u78 78),Z619,Z619⟩,⟨(R Z1736 u42 42),(R Z5850 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2670,(R Z6842 u94 94),Z2670,Z2670⟩,Z3644⟩,⟨⟨Z892,(R Z5300 u124 124),Z892,Z892⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6142,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z2881 u64 64),Z7099,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4404,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1178,(R Z5483 u91 91),Z1178,Z1178⟩,⟨Z2259,Z6422,Z2259,Z2259⟩,⟨Z3158,(R Z7401 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z428 65),(R Z4791 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z5796,Z1367,Z1367⟩,⟨(R u128 Z2483 128),Z6646,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3458,(R Z7700 u95 95),Z3458,Z3458⟩⟩,⟨⟨Z663,Z5199,Z663,Z663⟩,⟨Z1805,(R Z5866 u124 124),Z1805,Z1805⟩,⟨Z2704,Z6920,Z2704,Z2704⟩,Z3732⟩,⟨⟨Z956,(R Z5320 u91 91),Z956,Z956⟩,⟨(R u103 Z2065 103),Z6206,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),(R (R Z7141 u46 46) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4038 u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z5389,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2174 106),Z6270,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2945 121),Z7242,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z254 u22 22) u38 38),Z4643,(R (R Z254 u22 22) u38 38),(R (R Z254 u22 22) u38 38)⟩,⟨(R u96 Z1226 96),(R (R Z5503 u91 91) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7491 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4819 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1473,(R Z5820 u124 124),Z1473,Z1473⟩,⟨Z2576,Z6732,Z2576,Z2576⟩,⟨Z3548,(R (R Z7778 u46 46) u95 95),Z3548,Z3548⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5228,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1860 68),Z6006,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R (R Z7005 u46 46) u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4247,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5409 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2195,Z6318,Z2195,Z2195⟩,⟨(R u57 Z3001 57),(R Z7287 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4698 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,Z5562,Z1300,Z1300⟩,⟨Z2413,(R Z6550 u94 94),Z2413,Z2413⟩,⟨Z3357,(R Z7600 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z581 68),(R Z4878 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5838,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2639,(R Z6783 u94 94),Z2639,Z2639⟩,Z3594⟩,⟨⟨(R u65 Z840 65),Z5287,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2008 103),(R Z6086 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2834 117),Z7071,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4360 u91 91) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R Z5429 u91 91),Z1135,Z1135⟩,⟨Z2230,(R Z6366 u95 95),Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R Z7364 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z387,(R Z4775 u78 78),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z5578 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6608,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3417,(R Z7655 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z637 79),(R Z4894 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u106 Z1746 106),(R Z5854 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2675,(R (R Z6852 u46 46) u95 95),Z2675,Z2675⟩,Z3651⟩,⟨⟨(R u86 Z903 86),(R Z5304 u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6154 u46 46),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u128 Z2894 128),(R Z7118 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4414,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R Z5487 u91 91),Z1182,Z1182⟩,⟨Z2267,(R Z6434 u46 46),Z2267,Z2267⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7434 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z440,(R Z4795 u78 78),Z440,Z440⟩,⟨Z1403,Z5801,Z1403,Z1403⟩,⟨Z2489,(R Z6660 u46 46),Z2489,Z2489⟩,⟨Z3472,(R Z7727 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z675 u46 46),Z5203,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1822 4),(R Z5870 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z6934,Z2715,Z2715⟩,Z3738⟩,⟨⟨(R Z968 u91 91),(R Z5325 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2083,(R Z6218 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7164,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5394 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2180 106),(R Z6280 u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),(R Z7251 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4660,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),(R (R Z5507 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u101 101),Z6510,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7516,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4823 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u94 94),Z5824,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2585,(R Z6739 u95 95),Z2585,Z2585⟩,⟨Z3574,(R Z7785 u95 95),Z3574,Z3574⟩⟩,⟨⟨Z771,(R Z5232 u124 124),Z771,Z771⟩,⟨Z1865,Z6022,Z1865,Z1865⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u118 118),Z7038,(R (R u117 (R Z2752 u101 101) 117) u118 118),(R (R u117 (R Z2752 u101 101) 117) u118 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4258,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5413,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z7302,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4714,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,Z5566,Z1311,Z1311⟩,⟨(R u79 Z2431 79),(R Z6560 u94 94),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3375,Z7624,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z589 68),(R Z4882 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z5842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z6789 u46 46),Z2649,Z2649⟩,Z3620⟩,⟨⟨(R u65 Z851 65),Z5291,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2013 103),Z6112,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7077,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4388,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1148,(R Z5475 u91 91),Z1148,Z1148⟩,⟨Z2236,(R Z6386 u46 46),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7368 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4779 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1346,Z5582,Z1346,Z1346⟩,⟨Z2459,Z6620,Z2459,Z2459⟩,⟨Z3424,(R Z7674 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4898 u78 78) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1787 u39 39),Z5858,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2680,Z6888,Z2680,Z2680⟩,Z3694⟩,⟨⟨Z924,Z5308,Z924,Z924⟩,⟨(R Z2056 u38 38),Z6174,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2904,Z7126,Z2904,Z2904⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4596,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R (R Z5491 u91 91) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2272 106),(R Z6453 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3232 u64 64),(R Z7448 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4799 u78 78) u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1420 u32 32),Z5807,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u128 Z2496 128),Z6668,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3491,(R Z7742 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z733 79),Z5207,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z6961 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R u4 Z976 4),Z5333,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2102 57),Z6234,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z7192 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4020 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29443 ok29443)
