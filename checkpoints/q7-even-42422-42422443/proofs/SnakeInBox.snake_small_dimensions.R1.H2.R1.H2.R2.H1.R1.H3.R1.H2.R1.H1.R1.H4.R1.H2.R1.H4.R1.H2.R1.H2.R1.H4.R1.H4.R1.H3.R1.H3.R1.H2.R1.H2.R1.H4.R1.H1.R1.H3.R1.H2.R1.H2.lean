import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s36312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 1153043560733065242) (lf 90117)) (node (lf 122608365592719) (lf 1035947769988956250) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866543) (lf 1144026463994773580) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241787937) (lf 1153025967607234572) (lf 6241787937) (lf 6241787937))) (node (node (lf 1384593) (lf 3375473) (lf 1044923081460252704) (lf 1384593)) (node (lf 7046766629) (lf 7896044219945569435678) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 124804636262420) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 828740402936217614) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 1144001175831429150) (lf 7305793455477668479024) (lf 10805715085)) (node (lf 1450033) (lf 981902372551442476) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 140752723410980) (lf 16040730767) (lf 16040730767)) (node (lf 1728691) (lf 1044936275599491092) (lf 1728691) (lf 1728691))) (node (node (lf 14698143899) (lf 1035926877187244037) (lf 1153043563014766652) (lf 14698143899)) (node (lf 104465551376534) (lf 8486421107193269551156) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976533143) (lf 6493893502061884063756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 8560081966206000955414) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3342661) (lf 7010555469509138186272) (lf 1204359)) (node (lf 1335331) (lf 1135032459483644004) (lf 1335331) (lf 1335331)) (node (lf 3825606689) (lf 9298185953719744233562) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 5903633721598635327502) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403029131) (lf 3375485) (lf 828752497564123172) (lf 10403029131)) (node (lf 3020251171) (lf 9298122870339612098590) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 17181728788) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 999877188910809102) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 119852807585797) (lf 1153040263674527792) (lf 14161240211)) (node (lf 1466419) (lf 1135033558256893996) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 124806381666352) (lf 7583965257) (lf 7583965257)) (node (lf 1024123) (lf 1044949469739221012) (lf 1024123) (lf 1024123))) (node (node (lf 103364831690892) (lf 981886982274367546) (lf 1153043563685855302) (lf 103364831690892)) (node (lf 94905178124558541550665754) (lf 1035926877858742324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 6051207673089068548108) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293455) (lf 1153024868766679062) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3473751) (lf 7010609512704666730528) (lf 1613957)) (node (lf 88255274414894044227608580) (lf 139646903238768) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 7674539167076483022862) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 139647037456389) (lf 6789194543922755797030) (lf 13758505101)) (node (lf 90671650296583557193433100) (lf 837765192095219756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458688525) (lf 1022431474957811738) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 828750296124751892) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 138547525812268) (lf 1153029269094957112) (lf 118208171532435)) (node (lf 29140480991253) (lf 837765195719196718) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 882808887701962812) (lf 14698602707) (lf 14698602707)) (node (lf 141304224653501) (lf 6125039690877872898070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52231030448159) (lf 1144016568860000314) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 9298122885732774887482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 720652912367501324) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277083) (lf 1153043560464629782) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3375461) (lf 7674728328156437577760) (lf 335889)) (node (lf 11342766243) (lf 7527055295275178770462) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 140752723214348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 6789140487533087719438) (lf 15638257893) (lf 15638257893))) (node (node (lf 6420178585566483398790) (lf 981871589111578654) (lf 8560118009296671146032) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 1144013269854748716) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323533) (lf 1022435873407041568) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 140748494503956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393367) (lf 95666438012974) (lf 855787289467928636) (lf 12416393367)) (node (lf 103366241173668) (lf 1035923579323858990) (lf 103366241173668) (lf 103366241173668)) (node (lf 48934106488855) (lf 1022435876628267088) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 738672808435154966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326811) (lf 1144026464464650316) (lf 122606352326811) (lf 122606352326811)) (node (lf 138551150198964) (lf 9372080998813587701818) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587355) (lf 8560081960708442816524) (lf 17114587355) (lf 17114587355)) (node (lf 3391789) (lf 1153018271965249562) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 6936714450018637217824) (lf 548871)) (node (lf 8191210140627843072142) (lf 119854284357639) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9371927891819419615318) (lf 17114325151) (lf 17114325151)) (node (lf 1585318752055590944) (lf 8191291194421656813580) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 1646761) (lf 3482023) (lf 1153049058693939232) (lf 1646761)) (node (lf 11342766245) (lf 837756399626174494) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 124805575901204) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 7010609502809062080526) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 98964972404780) (lf 1153029268558086192) (lf 14027071633)) (node (lf 3288703017) (lf 1135024762163740716) (lf 3288703017) (lf 3288703017)) (node (lf 16040845511) (lf 1022431475763118118) (lf 16040845511) (lf 16040845511)) (node (lf 7852564533) (lf 103360267517972) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 98964972896308) (lf 999903577189875774) (lf 14698111115)) (node (lf 1405154423310975000) (lf 8043744285419708792884) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962077846) (lf 639588119074684940) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260681) (lf 7231952421693516349462) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293511) (lf 792721501521838112) (lf 1335435)) (node (lf 12013838499) (lf 126452763590758) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969377509408) (lf 1135026961187209306) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 130307766132901) (lf 6936651389728249266190) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624270987) (lf 3473789) (lf 846766896073637924) (lf 13624270987)) (node (lf 3959775267) (lf 9298140884738121613342) (lf 3959775267) (lf 3959775267)) (node (lf 1679563) (lf 846759199962005526) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 792716001010696212) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243022085866012676) (lf 125353251864620) (lf 1153043562209460272) (lf 1243022085866012676)) (node (lf 3959840803) (lf 1144052852273938476) (lf 3959840803) (lf 3959840803)) (node (lf 14027432081) (lf 140752723509296) (lf 14027432081) (lf 14027432081)) (node (lf 2072827) (lf 1044957166320730132) (lf 2072827) (lf 2072827))) (node (node (lf 12617728140) (lf 1026922976333217799) (lf 1153040265822011472) (lf 12617728140)) (node (lf 105016045559987) (lf 9372080995515052818484) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961242) (lf 8559964867118130970636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 8560145016600784257046) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3391835) (lf 8191201133424225517600) (lf 319495)) (node (lf 810740302977712260) (lf 783713199668428830) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758931139) (lf 1022405085738827788) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 6125039686479826386958) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 25840603750411) (lf 86870478651422) (lf 8560118003799113007142) (lf 25840603750411)) (node (lf 90673421238057828838834188) (lf 1026916379263352876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 140752723329050) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 891800691847462932) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 810743599498428462) (lf 8191291218610912624696) (lf 1253401)) (node (lf 64325255864357) (lf 8043699246124900122670) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698569875) (lf 972880880249536572) (lf 14698569875) (lf 14698569875)) (node (lf 139105000063164) (lf 7010483406417541988374) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 34636696870927) (lf 963882476215304199) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107771) (lf 981886980865081402) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 6493992581253686394892) (lf 8523604059) (lf 8523604059)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3506533) (lf 7674737335355692335136) (lf 598057)) (node (lf 11745419427) (lf 783713204097630238) (lf 11745419427) (lf 11745419427)) (node (lf 15503794375) (lf 1022407284896333838) (lf 15503794375) (lf 15503794375)) (node (lf 909421) (lf 1153012773601722382) (lf 909421) (lf 909421))) (node (node (lf 3288473615) (lf 1026907585519583262) (lf 7674692308155511570480) (lf 3288473615)) (node (lf 131403519221927) (lf 1026922976333217836) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1130531060557086752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 882802288551657492) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 1135002772669693998) (lf 8191246184813662093372) (lf 14564139161)) (node (lf 12416606359) (lf 9372080992216517935150) (lf 12416606359) (lf 12416606359)) (node (lf 103366625961301253300994070) (lf 140752723771472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1148555359906676926) (lf 6494001593950499291158) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282383) (lf 1026938371710943318) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 963882477960216652) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 7305739392490930634764) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 7010609509406131847194) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 8560027928508030550048) (lf 286739)) (node (lf 2214846489) (lf 1144034161180262490) (lf 2214846489) (lf 2214846489)) (node (lf 4228358193) (lf 1035945569556414550) (lf 4228358193) (lf 4228358193)) (node (lf 811075) (lf 720654007852498958) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3391859) (lf 7231916400593078714404) (lf 1812045835)) (node (lf 11879653541) (lf 8043699237328807100446) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 103360737280020) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1153024868229808142) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 102263507337260) (lf 1153030368069730352) (lf 1543675923)) (node (lf 7583703057) (lf 119854284357676) (lf 7583703057) (lf 7583703057)) (node (lf 999913480043151502) (lf 1022418282294476848) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248887001) (lf 104459779162132) (lf 17248887001) (lf 17248887001))) (node (node (lf 120409073901723) (lf 1144013270325116980) (lf 1044942872669552708) (lf 120409073901723)) (node (lf 1515689) (lf 8412697181293080428596) (lf 1515689) (lf 1515689)) (node (lf 5973401625) (lf 738667307118788620) (lf 5973401625) (lf 5973401625)) (node (lf 3195149) (lf 8560117995003019984918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 6936804522011184791584) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135033558995271782) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040484) (lf 675618015605342222) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 3383707) (lf 7674728330355460833316) (lf 1155085)) (node (lf 11745452171) (lf 9371972897029367824414) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 124804636835862) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 140747554865172) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 126452763508780) (lf 846777891189915704) (lf 47830836371475)) (node (lf 12148170915) (lf 810743597954924590) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1022431476971077688) (lf 5839151171) (lf 5839151171)) (node (lf 2072701) (lf 6493947550754970746902) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 1035930175722176519) (lf 999917870841036888) (lf 18144022454287)) (node (lf 103916399583387) (lf 8486421110491804434490) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 7674539165976971395084) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 1153029266813255702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3539291) (lf 7305766425083811184672) (lf 1368199)) (node (lf 1026919682362613892) (lf 963857187447603230) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15369576645) (lf 1130500272888872972) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 7010483402019495477262) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961448981879765196806) (lf 810734803405406238) (lf 1153040263003439142) (lf 9961448981879765196806)) (node (lf 25841409253391) (lf 837768490630152236) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 1022418281220735008) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 140748226035732) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 963865986829303854) (lf 999900278654992440) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 963865985285799982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14497235140) (lf 140750105632828) (lf 14497235140) (lf 14497235140)) (node (lf 14093884496544902529118) (lf 8191075027137100775446) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52231030431767) (lf 1026932874152804428) (lf 52231030431767) (lf 52231030431767)) (node (lf 4094074925) (lf 1026922977138868282) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1153011673955860492) (lf 8523603999) (lf 8523603999)) (node (lf 3326245) (lf 8560009910810986151962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253511) (lf 3211625) (lf 936836689597956128) (lf 1253511)) (node (lf 8486285992611741450374) (lf 7527082316872943042590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 846754801915494414) (lf 15503909063) (lf 15503909063)) (node (lf 1007727) (lf 7231916388498450808846) (lf 1007727) (lf 1007727))) (node (node (lf 5435957261) (lf 86870344990750) (lf 8560136023695180660784) (lf 5435957261)) (node (lf 105015105872015) (lf 1144016568389681196) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415751) (lf 1022413883442593828) (lf 14027415751) (lf 14027415751)) (node (lf 811059) (lf 1044931877552914452) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 837768495797583924) (lf 8191291220809935880252) (lf 50031738740763)) (node (lf 12819259559) (lf 8412553066105004310580) (lf 12819259559) (lf 12819259559)) (node (lf 122610110882003) (lf 124809468690524) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195139) (lf 6789194535126662774806) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031895) (lf 117656804786262) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 8486484170782192386124) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376104025) (lf 8560117989505461846028) (lf 6376104025) (lf 6376104025)) (node (lf 3375413) (lf 8560145018799807512602) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7010510433512864399392) (lf 1204357)) (node (lf 270353) (lf 125353251962980) (lf 270353) (lf 270353)) (node (lf 4228259873) (lf 1144031961552912470) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 882783596853755918) (lf 1859779) (lf 1859779))) (node (node (lf 5033287691) (lf 3252619) (lf 8560081973902582349860) (lf 5033287691)) (node (lf 15637815465) (lf 9371864810638310735902) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 15234465812) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1153025967741452302) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 112159112134700) (lf 8560226095687728234544) (lf 10403111059)) (node (lf 97318457376912) (lf 125351842578476) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071978770662473870) (lf 1022431476434206768) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17181769944) (lf 1044942872669356052) (lf 17181769944) (lf 17181769944))) (node (node (lf 10805797005) (lf 918836583665713159) (lf 1153040265150922822) (lf 10805797005)) (node (lf 34638710399003) (lf 9371927873127721943092) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777865) (lf 76971988123660) (lf 1777865) (lf 1777865)) (node (lf 3162383) (lf 7674692293861860409366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3244369) (lf 828750298540867616) (lf 303109)) (node (lf 55528894341157) (lf 138546787516421) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1135033558256975974) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 5903651735997144842254) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 1153035864822644772) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 1134993975838375966) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1022405086678351898) (lf 14698504331) (lf 14698504331)) (node (lf 138554371768524) (lf 140747823333396) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10256777031044682629126) (lf 9060614188) (lf 8560145035292481929272) (lf 10256777031044682629126)) (node (lf 1466515) (lf 7896044228741662457902) (lf 1466515) (lf 1466515)) (node (lf 1761491) (lf 1130531062167699512) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347516) (lf 8191048005539336503318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121431) (lf 102262098051079) (lf 1044957166320730204) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 8043744288718243676218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 7010483400919983849484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 1153040261929697302) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3440993) (lf 8191210140623480274976) (lf 598023)) (node (lf 10846892702916925472774) (lf 86868935147550) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687899719) (lf 1022425976460066828) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 8191075022739054264334) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911371) (lf 963857187447488517) (lf 7231952435987167510576) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 1026919677798285356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1130507970812559392) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 936838887815544852) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 1026916379263352839) (lf 1153043562746331192) (lf 3825475609)) (node (lf 103916265447589) (lf 9371927869829187059758) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 1022431477910601798) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457101795695841518534718) (lf 6789140491931134230550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572614550765582) (lf 112159112429644) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 9298194943326812946490) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418591) (lf 7231916387398939181068) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 7010555466210603302938) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3391851) (lf 972865486616985632) (lf 1253509)) (node (lf 3825541159) (lf 810734801861902366) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1022439170734014478) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 8560081961807954444302) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 1134993976442454046) (lf 855780692398161968) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1035940071326973996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 1022431475628900388) (lf 16040730823) (lf 16040730823)) (node (lf 2056403) (lf 882806686598234132) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033136959498) (lf 963869285229969460) (lf 1153040264479834172) (lf 10404368998033136959498)) (node (lf 104465954128038) (lf 9371783757939645825076) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610110881943) (lf 140752723886174) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 7674638250666331865110) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592731) (lf 1144031962157006934) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 9371972922318135263308) (lf 12819325103) (lf 12819325103)) (node (lf 6376071201) (lf 1153024868095590412) (lf 6376071201) (lf 6376071201)) (node (lf 3309881) (lf 8191291202118238208026) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 1153049058291286042) (lf 155653)) (node (lf 7010483411371519295630) (lf 1035947770123173978) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866527) (lf 8412697199984778100822) (lf 140200551866527) (lf 140200551866527)) (node (lf 5973352481) (lf 8191237151226128269324) (lf 5973352481) (lf 5973352481))) (node (node (lf 1646737) (lf 3408241) (lf 140748226527264) (lf 1646737)) (node (lf 3825606697) (lf 8043618172535514284062) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 124804904730644) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 8191183109130111352846) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 95666437472300) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 3288719405) (lf 1026938369496236076) (lf 3288719405) (lf 3288719405)) (node (lf 14966939847) (lf 1022413883576811558) (lf 14966939847) (lf 14966939847)) (node (lf 137454121795762) (lf 140749836845076) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 1153049060572987452) (lf 12550627475)) (node (lf 1515577) (lf 918833287546896436) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 6789041407241773760524) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178761) (lf 1153018271696814102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3162439) (lf 7231916398394055458848) (lf 1335431)) (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 9371972930014716657754) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280612) (lf 6051207674188580175886) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476770955) (lf 3391869) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 3959791659) (lf 9371909846634584522782) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 1022405086409916438) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 140747018567694) (lf 7584194637) (lf 7584194637))) (node (node (lf 945853788618670227) (lf 119852807585799) (lf 999895880608481328) (lf 945853788618670227)) (node (lf 3959857203) (lf 1144040757645852716) (lf 3959857203) (lf 3959857203)) (node (lf 7583965201) (lf 1022439173015715888) (lf 7583965201) (lf 7583965201)) (node (lf 1040507) (lf 140751447654420) (lf 1040507) (lf 1040507))) (node (node (lf 10738679948) (lf 981886982408585274) (lf 1153049061244076102) (lf 10738679948)) (node (lf 94905178124558541550600218) (lf 9371981916323250487348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 6493929530858903093260) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 7231979443291280621590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7674692299359418548256) (lf 1105927)) (node (lf 99517145063587) (lf 139647037456496) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 124803965157388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 8191048001141289992206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 86864371630085) (lf 7674638259462424887334) (lf 918813498284261508)) (node (lf 90673421238059478307651620) (lf 918829986595848236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 124804905271322) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 846764694902669332) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 139646903238700) (lf 7674737348549831868472) (lf 14429642899)) (node (lf 33538930286629) (lf 9297996778346138517550) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 891816086956720188) (lf 14430134467) (lf 14430134467)) (node (lf 140754468946156) (lf 6493974572352735019030) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 17044242358287) (lf 1144016568994218042) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9371909862027747311674) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 8191075021639542636556) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 1153049058022850582) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598033) (lf 3391845) (lf 8191237162221244547104) (lf 598033)) (node (lf 11745435815) (lf 7895990176750040891422) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504451858438) (lf 124804099375118) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257833) (lf 738668410388643854) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 981871586225405959) (lf 1153022671488221232) (lf 1187857)) (node (lf 97318524510351) (lf 918836583665713196) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 124805307924512) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 828759092217905172) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 95665028186119) (lf 1153025970828460092) (lf 14563877015)) (node (lf 103366442524836) (lf 9371981913024715604014) (lf 103366442524836) (lf 103366442524836)) (node (lf 47834326425623) (lf 124808529150032) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061709118554334) (lf 8191093041535610290198) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88521357582479) (lf 1144026464598868044) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 8043744298613848326220) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1153018271025725452) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 7674674281662374150170) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 7010501426313609642016) (lf 155659)) (node (lf 8191210140077751713934) (lf 119855828041818) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551768223) (lf 1026938370301657174) (lf 140200551768223) (lf 140200551768223)) (node (lf 1585318751787155488) (lf 1153035863212032012) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 7379454317793767374980) (lf 3506545) (lf 6789194542823244169252) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 9297996769550045495326) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 124805710135316) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 7674692289463813898254) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 98959536521223) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 3288702993) (lf 1144031961552699436) (lf 3288702993) (lf 3288702993)) (node (lf 14966907023) (lf 124805710577702) (lf 14966907023) (lf 14966907023)) (node (lf 8523800679) (lf 1044938474622779412) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 98965107114036) (lf 140750239793214) (lf 14698373275)) (node (lf 12416622761) (lf 8486466143189543338036) (lf 12416622761) (lf 12416622761)) (node (lf 999917328870719638) (lf 8190993956846249820172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8191147090228696973344) (lf 1597579)) (node (lf 11476983971) (lf 126451354222599) (lf 11476983971) (lf 11476983971)) (node (lf 1441184869865881632) (lf 1144034160576168026) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108474179749) (lf 7010438366023221690382) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3506557) (lf 8560136017098110894116) (lf 11476885643)) (node (lf 3959775243) (lf 9371927861033094037534) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1022421579084578838) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 828744798566531092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243022086067363844) (lf 125351036813319) (lf 1153049059767681072) (lf 1243022086067363844)) (node (lf 3959840787) (lf 6862999539014284247086) (lf 3959840787) (lf 3959840787)) (node (lf 114912656949392) (lf 140754334122032) (lf 114912656949392) (lf 114912656949392)) (node (lf 2089211) (lf 140752387293204) (lf 2089211) (lf 2089211))) (node (node (lf 12617777292) (lf 1026922978682372154) (lf 999913472794525776) (lf 12617777292)) (node (lf 105016045559979) (lf 7896125300132025040954) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357895706) (lf 1153003977374351372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3440987) (lf 8560136014899087638560) (lf 581639)) (node (lf 1026913085091496068) (lf 810734797835304990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840311491) (lf 1022407284762116108) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044962122311188646) (lf 6493974567954688507918) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81604190059559036492267526) (lf 783713205506916382) (lf 1153022670817132582) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 95665028186156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625468941) (lf 1022407286104293408) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958119) (lf 936836688792256532) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 837765197262700590) (lf 8560226100085774745656) (lf 1677910037)) (node (lf 33538661720085) (lf 918829989012013102) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 103360737542204) (lf 14564352197) (lf 14564352197)) (node (lf 2089087) (lf 7231844335302459260950) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 963882479503720524) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 9298140900131284402234) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087583) (lf 6789140486433576091660) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 7674566195271317061658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3539301) (lf 8560181050895361425440) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 9297942726354516951070) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430036163) (lf 1022408384407977998) (lf 14430036163) (lf 14430036163)) (node (lf 893003) (lf 6789194530728616263694) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 1035914782559158279) (lf 7969840213335401267248) (lf 5435957263)) (node (lf 105015240155279) (lf 1035930175722176556) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697804) (lf 140752723378208) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 936845484885409812) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 1153030368875036732) (lf 1269787)) (node (lf 12819308711) (lf 7527109350565335220276) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038939215151126) (lf 124809066020952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067261) (lf 6789149499130388987926) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606352326799) (lf 1035945570965700694) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 9298122895628379537484) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 7674674273965792755724) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408175) (lf 7674692296060883664922) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 1153011675298037792) (lf 548899)) (node (lf 2214846481) (lf 1035953265466703877) (lf 2214846481) (lf 2214846481)) (node (lf 4228358177) (lf 9298194958719975735382) (lf 4228358177) (lf 4228358177)) (node (lf 811043) (lf 738668406630416398) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3424627) (lf 7674638258362913259556) (lf 2885787659)) (node (lf 12416524453) (lf 8412634118803669221406) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 124807186710548) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 7674701296663068655630) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 102258474057735) (lf 7969930285327948841008) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 1135026961187029036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074081079438) (lf 846773493613166640) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17248886969) (lf 1044939574134423572) (lf 17248886969) (lf 17248886969))) (node (node (lf 120409073868947) (lf 1144013270459334708) (lf 140750642446404) (lf 120409073868947)) (node (lf 1515673) (lf 8486484157588052852788) (lf 1515673) (lf 1515673)) (node (lf 1549287205854838808) (lf 792710503452540940) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244301) (lf 1153022669743390742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7010591498306157215776) (lf 1089541)) (node (lf 55528357404707) (lf 1144040757645852677) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 8191029986742780477454) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 8191237164420267802660) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 1035914783230836766) (lf 12550758563) (lf 12550758563)) (node (lf 1794251) (lf 1022439171270885398) (lf 1794251) (lf 1794251)) (node (lf 16980484325) (lf 828746997589819412) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256524826167014998022) (lf 126452897726508) (lf 8560136028093227171896) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 9297969756748374245422) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1130517868027969592) (lf 5839151123) (lf 5839151123)) (node (lf 68727329366109) (lf 6936669408524805292054) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636831121435) (lf 1035930177937129530) (lf 140751984623704) (lf 34636831121435)) (node (lf 105015911276715) (lf 918836586081779770) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868874) (lf 6051252709085342334988) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211543) (lf 1153030366324899862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7674701306558673305632) (lf 1630343)) (node (lf 1368103) (lf 981871586225520670) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 1022418279878557708) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498697) (lf 7231844330904412749838) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961448981879698046982) (lf 837756401035460638) (lf 999890383050342438) (lf 9961448981879698046982)) (node (lf 34637770743823) (lf 918833285130780716) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 846764697520144416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 792723697592205332) (lf 1958063) (lf 1958063))) (node (node (lf 2214797333) (lf 981880385204600878) (lf 1044936275599786040) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 9371909855430677545006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1720516) (lf 140754334220348) (lf 1720516) (lf 1720516)) (node (lf 14093884496544902529086) (lf 8560009908611962896406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52231030431759) (lf 1026932871938015239) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389107765) (lf 9298185936127558189114) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 6789194529629104635916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 1153009475872096282) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3309929) (lf 8191291205416773091360) (lf 1384583)) (node (lf 1384489) (lf 7896017198347805163550) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022425976594284558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 86868935032839) (lf 1153024870511509552) (lf 3288604689)) (node (lf 131403384938639) (lf 963882476215304236) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989003) (lf 1022418281489170468) (lf 14966989003) (lf 14966989003)) (node (lf 679987) (lf 140749299908628) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 918833288956182580) (lf 1153035866433257532) (lf 50031738707987)) (node (lf 12819259543) (lf 8486340042399976734772) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748167) (lf 127558583386204) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 6936768487716607623190) (lf 3227907) (lf 3227907))) (node (node (lf 122606218076311) (lf 1135024762768031830) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 981896876469731404) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376104017) (lf 1153022669072302092) (lf 6376104017) (lf 6376104017)) (node (lf 3424565) (lf 1153025968546758682) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8560036935707285307424) (lf 1335429)) (node (lf 10805829785) (lf 125353386180708) (lf 10805829785) (lf 10805829785)) (node (lf 4094107697) (lf 9372081014206750490710) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 1044913185855012878) (lf 1859747) (lf 1859747))) (node (node (lf 2885902347) (lf 3449251) (lf 1153018272636338212) (lf 2885902347)) (node (lf 15637881001) (lf 8043744273325080887326) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 124809468690452) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 1153029266276384782) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 112155286667271) (lf 1153035865627951152) (lf 12013723795)) (node (lf 11879694480) (lf 1135032458745249836) (lf 11879694480) (lf 11879694480)) (node (lf 1712209) (lf 936845487771353136) (lf 1712209) (lf 1712209)) (node (lf 17181769912) (lf 936857579513495572) (lf 17181769912) (lf 17181769912))) (node (node (lf 12684894363) (lf 918836587625283642) (lf 999907975236386886) (lf 12684894363)) (node (lf 34638576115739) (lf 8486529193584326639668) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777817) (lf 1044912086343385100) (lf 1777817) (lf 1777817)) (node (lf 3211535) (lf 7969840199041750106134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 565253) (lf 3342673) (lf 8191183119025716002848) (lf 565253)) (node (lf 88253503491431971867082756) (lf 138547391594608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530236715075) (lf 1144040757645934694) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798918) (lf 6493947546356924235790) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 999889283538714660) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 1144001175227334686) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1022407285701640218) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 738678302235164692) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 138546786959365) (lf 1153025970560024632) (lf 10671562903)) (node (lf 12550824099) (lf 8043618181331607306286) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 140752723574840) (lf 1794259) (lf 1794259)) (node (lf 14020088513050675216444) (lf 8559982887014198624278) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 52229017165847) (lf 102263641997370) (lf 140752387293276) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 8412679170193105797178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 7231844329804901122060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 999881586957320214) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204805) (lf 3473761) (lf 8560145022098342395936) (lf 204805)) (node (lf 88859811084653856798556166) (lf 1134993975837818910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687883331) (lf 124803965747212) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227497) (lf 8560009904213916385294) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671480971) (lf 963857190602063902) (lf 7674674293757002055728) (lf 10671480971)) (node (lf 91277957880799342247591950) (lf 1035926877187244076) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1022425977802244128) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 90166127788052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 1026916381612605486) (lf 1153049060304551992) (lf 5972959257)) (node (lf 846777897163571364) (lf 1026916380069101614) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106587159) (lf 124807858061382) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358887647) (lf 6936714444521079078934) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357615255) (lf 112159246647372) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 9371981919621785370682) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 7674638245168773726220) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 7674638252865355120666) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3457387) (lf 8191327234213792120864) (lf 1384581)) (node (lf 7046766631) (lf 9297969747952281223198) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 1044959917650018318) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1153018271159943182) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 1134993975837704199) (lf 8191210149419573297200) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 112157702848556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 124805576359972) (lf 14027382927) (lf 14027382927)) (node (lf 2056371) (lf 936849882931986452) (lf 2056371) (lf 2056371))) (node (node (lf 10671579283) (lf 981883683739484212) (lf 999902477678247996) (lf 10671579283)) (node (lf 104465954128022) (lf 7896125296833490157620) (lf 104465954128022) (lf 104465954128022)) (node (lf 119311441649815) (lf 140753059471464) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7969786155846221561878) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 1026940570734198874) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 1035940071998275660) (lf 12819325087) (lf 12819325087)) (node (lf 6376005665) (lf 7674701295563557027852) (lf 6376005665) (lf 6376005665)) (node (lf 3326265) (lf 1153035864151556122) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 6493992592248802672672) (lf 90119)) (node (lf 8191075032088930599054) (lf 119854284357637) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 981902374027870294) (lf 12819226783) (lf 12819226783)) (node (lf 1585318752055656528) (lf 1153029266142167052) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1384601) (lf 3441009) (lf 8560289137286418513952) (lf 1384601)) (node (lf 7046832169) (lf 8412553054010376405022) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 124805307432980) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 8560117990604973473806) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 95666571690028) (lf 882802290162434096) (lf 14026940557)) (node (lf 62125695688749) (lf 1035945568885194796) (lf 62125695688749) (lf 62125695688749)) (node (lf 13624729743) (lf 846767996055027750) (lf 13624729743) (lf 13624729743)) (node (lf 8389566565) (lf 855787287454646292) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 891817185998585918) (lf 14698111123)) (node (lf 3825639465) (lf 9298077846437966217268) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176150) (lf 7010402336126691033100) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211529) (lf 6936804516513626652694) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3211591) (lf 7674638256163890004000) (lf 1597575)) (node (lf 11208532131) (lf 1144039658738401380) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010400) (lf 1035947768579670106) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598382910851810972958756) (lf 6493929531958414721038) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13624254603) (lf 3416479) (lf 1153022670682914852) (lf 13624254603)) (node (lf 3020251147) (lf 8412697169198452523038) (lf 3020251147) (lf 3020251147)) (node (lf 6107521035) (lf 1022407285433204758) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 1153043559927758862) (lf 7584194605) (lf 7584194605))) (node (node (lf 1243006692703223812) (lf 119855827861548) (lf 1044931877553274928) (lf 1243006692703223812)) (node (lf 3557187619) (lf 138546787516460) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226405969936) (lf 1044959919931719728) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007707) (lf 127550328897556) (lf 1007707) (lf 1007707))) (node (node (lf 12617777306) (lf 1026922976333217797) (lf 972891874896052304) (lf 12617777306)) (node (lf 94905178115550791936065562) (lf 1135006070466281524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 6789077436038792790028) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 7674701301061115166742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3277145) (lf 7969840204539308245024) (lf 122887)) (node (lf 125906229436579) (lf 1144052852743716988) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512599404548) (lf 1022399588180606988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1071984270166999238) (lf 8559982882616152113166) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1171471) (lf 86870344433694) (lf 8560081975002093977638) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 963865983540641836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1022439171539320858) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 855771894291628052) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429708439) (lf 139647037456428) (lf 8560181064089500958776) (lf 14429708439)) (node (lf 33538930286613) (lf 9371783754641110941742) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 936852083230507068) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606910140) (lf 6789122477532624715798) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636696870935) (lf 963882476215304197) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124085) (lf 8412697184591615311930) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 8560009903114404757516) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 6493974574551758274586) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335897) (lf 3424613) (lf 8560172043696106668064) (lf 335897)) (node (lf 127005338443943) (lf 8412499010814847860766) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 1022399588314824718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 8191093037137563779086) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973581) (lf 981871589245796382) (lf 7010609521500759752752) (lf 1140973581)) (node (lf 105015240155303) (lf 963872580610506796) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697860) (lf 1022439171941974048) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958563) (lf 846773490995822612) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 95666572230702) (lf 1153029269363392572) (lf 12416458905)) (node (lf 12819308723) (lf 1135002771931398190) (lf 12819308723) (lf 12819308723)) (node (lf 52232641372183) (lf 1022439175163199568) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061709118554302) (lf 8560027923010472411158) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014166282391) (lf 981902375437156438) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341807) (lf 8412679180088710447180) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612319) (lf 7010591487311040937996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 8560117997202043240474) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7674584212968361459744) (lf 286731)) (node (lf 1318945) (lf 1135026961925505114) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 9298185951520720978006) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 827491) (lf 140746884349964) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3539313) (lf 6936768495413189017636) (lf 1138699)) (node (lf 12416524455) (lf 9371783745845017919518) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 124806381305876) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 846754801445732366) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 98965106622508) (lf 891809489417191472) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 1026940568519524396) (lf 7583703085) (lf 7583703085)) (node (lf 16040845455) (lf 1044959919260631078) (lf 16040845455) (lf 16040845455)) (node (lf 8523800663) (lf 140750105313300) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776339) (lf 1135006071070359604) (lf 1153043563148984382) (lf 102815008776339)) (node (lf 12416622745) (lf 963869283820683316) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 828744800982728726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3195211) (lf 8560081971703559094304) (lf 1597587)) (node (lf 12013854883) (lf 126452897808486) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 9372081016405773746266) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 7231799294908138962958) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624369291) (lf 3539325) (lf 1153024869706203172) (lf 13624369291)) (node (lf 11745452195) (lf 1026907583976079390) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 1022425977131155478) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 846759197344448532) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 125353386082348) (lf 7231970454783723536440) (lf 1237015)) (node (lf 1482931) (lf 8043591159733843034158) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 846777891659677752) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 140753058463764) (lf 2056411) (lf 2056411))) (node (node (lf 1302559) (lf 1035930175722176517) (lf 140751447752784) (lf 1302559)) (node (lf 105016045559963) (lf 8043699252721969889338) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 6493947545257412608012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293461) (lf 7674728322658879438870) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3473755) (lf 1153024869437767712) (lf 1171591)) (node (lf 8412526037914533249156) (lf 837756396002181150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369543875) (lf 1022408384273760268) (lf 15369543875) (lf 15369543875)) (node (lf 1071983720075411622) (lf 6789122473134578204686) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9961376916589078724614) (lf 783713205641134110) (lf 1153024869840420902) (lf 9961376916589078724614)) (node (lf 1433647) (lf 1135002771930857516) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1022408385615937568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 87967104499732) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 918829990421299246) (lf 1153035866164822072) (lf 2214797335)) (node (lf 64324987297813) (lf 9371864819434403758126) (lf 64324987297813) (lf 64324987297813)) (node (lf 14497235140) (lf 999902478013808700) (lf 14497235140) (lf 14497235140)) (node (lf 69826975227967) (lf 7674566193072293806102) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 34636696838159) (lf 981896877879017548) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 9371927876426256826426) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 7674584201973245181964) (lf 8523604055) (lf 8523604055)) (node (lf 3260709) (lf 720660608948895770) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1106053) (lf 3424615) (lf 1153030366995988512) (lf 1106053)) (node (lf 15503515811) (lf 9371729702649489375262) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 1022413881966198798) (lf 15503777987) (lf 15503777987)) (node (lf 892971) (lf 6936768483318561112078) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 1035914784774340638) (lf 846773493143404592) (lf 2214731789)) (node (lf 131403519221903) (lf 102262098051116) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 140754333990944) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 96763197653012) (lf 974931) (lf 974931))) (node (node (lf 50029859659795) (lf 1144009971924451374) (lf 7969930291925018607676) (lf 50029859659795)) (node (lf 12819308695) (lf 7896044232040197341236) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215052822) (lf 1044959922616074328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249059068) (lf 747680007689912342) (lf 17249059068) (lf 17249059068))) (node (node (lf 122608365609119) (lf 1035945571099918422) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 9371909871923351961676) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 828739303424589836) (lf 17114587295) (lf 17114587295)) (node (lf 3457327) (lf 1153024869035114522) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 6494001599448057430048) (lf 77978150488493595035746308)) (node (lf 270367) (lf 1035953265466703879) (lf 270367) (lf 270367)) (node (lf 4228325425) (lf 9371981935014948159574) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 792711602964168718) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3473779) (lf 792723700545093668) (lf 5033271307)) (node (lf 15637749925) (lf 918821192918990878) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 124807857881108) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 855762000700489742) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 102263641554988) (lf 936845485690978352) (lf 1812127763)) (node (lf 97318457376912) (lf 1144034160575987756) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071978771065159822) (lf 1022420481317765168) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248755897) (lf 936856480001851412) (lf 17248755897) (lf 17248755897))) (node (node (lf 120409073868939) (lf 918836583665713157) (lf 1153043563551637572) (lf 120409073868939)) (node (lf 12416622761) (lf 981883682330198068) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 828739301008375820) (lf 1777879) (lf 1777879)) (node (lf 3260685) (lf 7010609507207108591638) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3490125) (lf 7231952427191074488352) (lf 106501)) (node (lf 29140078370853) (lf 1144040758115811430) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 1135032458745348196) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 8559964868217642598414) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 936838888621211684) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 9298194927933650157598) (lf 12550758539) (lf 12550758539)) (node (lf 1663115) (lf 1044959918186889238) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 936833390257324052) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517438318590189256710) (lf 8926396460) (lf 1153024871048380472) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 9371756733043346669614) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 124806918537272) (lf 6107586627) (lf 6107586627)) (node (lf 68727329235005) (lf 7010456384819777716246) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52229017165851) (lf 102262098051077) (lf 1153043564893814872) (lf 52229017165851)) (node (lf 105015911276699) (lf 9298077849736501100602) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868826) (lf 6493974566855176880140) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227927) (lf 936831192039817238) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204807) (lf 3375457) (lf 7969849211738563002400) (lf 204807)) (node (lf 56628003282983) (lf 1026907583170314270) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 846753702403866636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 7674566188674247294990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96217938927759) (lf 837756401169678366) (lf 6936804530807277813808) (lf 96217938927759)) (node (lf 34637770711055) (lf 963869282075574316) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1022420480244023328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913457) (lf 828752495148040212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410069) (lf 1026916379263352837) (lf 140749837140024) (lf 3825410069)) (node (lf 101716973740197) (lf 981880383795314734) (lf 101716973740197) (lf 101716973740197)) (node (lf 1769668) (lf 1044959920871243838) (lf 1769668) (lf 1769668)) (node (lf 14093884496544902398014) (lf 1153009475603660822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86441664369572614550798358) (lf 1035940071326973957) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 9371972912422530613306) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938719) (lf 6936768482219049484300) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211559) (lf 7674584209669826576410) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3342697) (lf 8560226086891635212320) (lf 1646727)) (node (lf 2751782949) (lf 8043591150937750011934) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1022431474152505358) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 792711605917188110) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 86870479208478) (lf 7305766433879904206896) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 981896874993221676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 846766896543399972) (lf 14027415695) (lf 14027415695)) (node (lf 111830139851395718072385586) (lf 846777889042399252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707979) (lf 918833285130780679) (lf 972880879779774524) (lf 50031738707979)) (node (lf 12013854871) (lf 837768494254080052) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748119) (lf 17181728860) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7010555464011580047382) (lf 3260675) (lf 3260675))) (node (node (lf 105014032031887) (lf 1135024762902249558) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 9371927886321861476428) (lf 69823216705567) (lf 69823216705567)) (node (lf 6376103969) (lf 7674692288364302270476) (lf 6376103969) (lf 6376103969)) (node (lf 3473717) (lf 7674728324857902694426) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1153012774809681952) (lf 1597573)) (node (lf 10805829777) (lf 1135032459349426276) (lf 10805829777) (lf 10805829777)) (node (lf 4094107681) (lf 8486529214475047567450) (lf 4094107681) (lf 4094107681)) (node (lf 1876069) (lf 140747017977870) (lf 1876069) (lf 1876069))) (node (node (lf 5033385995) (lf 3187075) (lf 7010591500505180471332) (lf 5033385995)) (node (lf 1400875) (lf 8486466131094915432478) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 127558583386132) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1153030365788028942) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 112159246352428) (lf 972874282710007856) (lf 14161207443)) (node (lf 97318457376912) (lf 1144039658134208556) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843418185) (lf 1022435874480783408) (lf 62127843418185) (lf 62127843418185)) (node (lf 17181638840) (lf 1044943972181000212) (lf 17181638840) (lf 17181638840))) (node (node (lf 12684845197) (lf 963872583764852794) (lf 1044943972181180486) (lf 12684845197)) (node (lf 32439015923739) (lf 1026919678603984948) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 140746883760140) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 846759199492243478) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3408215) (lf 8560118000500578123808) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 138546787516423) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1144052852273938544) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 6789095451536813932558) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940491) (lf 86870344318983) (lf 1044925280483508260) (lf 9731940491)) (node (lf 33538393350157) (lf 9372080983420424912926) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 846761398985261082) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 747685501624123412) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 138547391594540) (lf 7674728341350577111096) (lf 14429659287)) (node (lf 12550824083) (lf 8412553062806469427246) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 140754334187576) (lf 1728707) (lf 1728707)) (node (lf 14020088513050138345532) (lf 1153006177068728342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636831121423) (lf 1135009369605242938) (lf 140753058463836) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 8486466146488078221370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 7305631306099873546252) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 140747555438614) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598021) (lf 3490145) (lf 1153025968949411872) (lf 598021)) (node (lf 10847144904496058220550) (lf 1144001175226777630) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027664485213765386246) (lf 1022439170599796748) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282128667113555558440) (lf 1153009475066789902) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222795) (lf 963857187447488519) (lf 828759094633889840) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 98963563118636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 1022431475360464928) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 999889283538255892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 1035923578652311557) (lf 7674701321951836094524) (lf 5973155865)) (node (lf 103366442524850) (lf 9298185929530488422446) (lf 103366442524850) (lf 103366442524850)) (node (lf 52232775721031) (lf 1022439174492110918) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 7010501420816051503126) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615247) (lf 1135019265209892940) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091067) (lf 1135009369001164858) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 792710506405560332) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326247) (lf 8191147086930162090010) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3506539) (lf 1153040262600785952) (lf 1646725)) (node (lf 3288670245) (lf 9371756724247253647390) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 140752723230734) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 7231952417295469838350) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 1134993976576671774) (lf 8560145030894435418160) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1135019264605519916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845521) (lf 1022439172210409508) (lf 16040845521) (lf 16040845521)) (node (lf 1859795) (lf 101161244229652) (lf 1859795) (lf 1859795))) (node (node (lf 10671579275) (lf 981883683873701940) (lf 1044938474623041596) (lf 10671579275)) (node (lf 101167016493206) (lf 8043699249423435006004) (lf 101167016493206) (lf 101167016493206)) (node (lf 122609976631447) (lf 639588114242846732) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 792716003963699222) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 1026940570868416602) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9371981929517390020684) (lf 17114325179) (lf 17114325179)) (node (lf 6241853521) (lf 855760901188861964) (lf 6241853521) (lf 6241853521)) (node (lf 3359035) (lf 140747823874074) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 6789140497428692369440) (lf 155655)) (node (lf 8191210140627843104910) (lf 119855693824090) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9298140915524447191126) (lf 17114325167) (lf 17114325167)) (node (lf 1585318752055656480) (lf 936825694481678348) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1646745) (lf 3457393) (lf 1153043561135718432) (lf 1646745)) (node (lf 7046897705) (lf 8486340030305348829214) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 137999446966292) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1153022669206519822) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 98959536521221) (lf 8560172052492199690288) (lf 11879587985)) (node (lf 7583703087) (lf 117655261069356) (lf 7583703087) (lf 7583703087)) (node (lf 14966939791) (lf 1022425978204897318) (lf 14966939791) (lf 14966939791)) (node (lf 8389566517) (lf 936852081955274772) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 98963563118597) (lf 1153040264614051902) (lf 12550627467)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 972895731106496662) (lf 7674485122781442850828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 7010591492808599076886) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7969786161343779700768) (lf 1204363)) (node (lf 11476967587) (lf 126451354222597) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969645944864) (lf 9371981937213971415130) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076771388835266596) (lf 6789077437138304417806) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3441021) (lf 7674692301558441803812) (lf 10403045515)) (node (lf 3959808043) (lf 981871587702292510) (lf 3959808043) (lf 3959808043)) (node (lf 12175256454401242972170) (lf 1022408384944848918) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8389501029) (lf 720658405899026452) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 125351036813317) (lf 140749300269104) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 139646433361964) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 140749300326448) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 17180622868) (lf 1007675) (lf 1007675))) (node (node (lf 103364831690892) (lf 1026922978548154426) (lf 8191327260602071187536) (lf 103364831690892)) (node (lf 94905178124557991190806554) (lf 1144013269855240244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 7010438364923710062604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 855766398747000854) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3359067) (lf 846764697050382368) (lf 188423)) (node (lf 125906229469349) (lf 1144052852877934716) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940561512800755716) (lf 1022401787203895308) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1071984270166999206) (lf 1153006176531857422) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 25840603766799) (lf 86864371630087) (lf 1153018272770555942) (lf 25840603766799)) (node (lf 90673421238059478307651596) (lf 981880382318559276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 1044959918455324698) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 882793492458504212) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 810743599364210734) (lf 936849883737489464) (lf 7895918115861830975622)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1022431477239513148) (lf 14698569923) (lf 14698569923)) (node (lf 140754468946108) (lf 6936696430122569564182) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 52228882915351) (lf 963882479369502796) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124077) (lf 8486484160886587736122) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1153009474932572172) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 6936696432321592819738) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598041) (lf 3457381) (lf 1153029267484344352) (lf 598041)) (node (lf 15503532199) (lf 8486285987109820284958) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 1022405085873045518) (lf 14430052551) (lf 14430052551)) (node (lf 1049465172316979368) (lf 8560027918612425900046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214731791) (lf 1026907585385365534) (lf 7231970450385677025328) (lf 2214731791)) (node (lf 97318524477583) (lf 981886979388424236) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 1044959918857977888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958547) (lf 855780690384781332) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 1135002772535476270) (lf 7969885255928744820796) (lf 14563942553)) (node (lf 12416606375) (lf 1144009971320356910) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038939215151174) (lf 1044959922079203408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118423230) (lf 1153011674626949142) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606352326807) (lf 981902375571374166) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 8486466156383682871372) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 7231952416195958210572) (lf 17114587351) (lf 17114587351)) (node (lf 3522861) (lf 1153022670011826202) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 738678305993293856) (lf 548875)) (node (lf 2214846489) (lf 1144034161046044762) (lf 2214846489) (lf 2214846489)) (node (lf 4228358201) (lf 9371972927815693402198) (lf 4228358201) (lf 4228358201)) (node (lf 843875) (lf 1153043559793541132) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3359091) (lf 7010555471708161441828) (lf 1006739467)) (node (lf 15637749927) (lf 7896125284738862252062) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 124806918242324) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 8191201123528620867598) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 102258474057733) (lf 8560181059691454447664) (lf 1204243)) (node (lf 7583703081) (lf 1035947767908483116) (lf 7583703081) (lf 7583703081)) (node (lf 1071978771065159878) (lf 140752723427366) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986798679) (lf 936853181466918932) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776331) (lf 1135006071204577332) (lf 1153035866970128452) (lf 102815008776331)) (node (lf 1515701) (lf 9371909858729212428340) (lf 1515701) (lf 1515701)) (node (lf 5973401673) (lf 720652908340871180) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 8191183113528157863958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3375437) (lf 1153018272367902752) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1135033558256893957) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1035953266137808996) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040516) (lf 7674521152677973508110) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 8191210142822503530532) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 9298185920734395400222) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1044917583901540372) (lf 8389500973) (lf 8389500973))) (node (node (lf 47830836387863) (lf 126450682658821) (lf 7674692312553558081592) (lf 47830836387863)) (node (lf 12550840499) (lf 8412526041208705155118) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1022420481854636088) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 5903651740395191353366) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454295) (lf 1035930177802911802) (lf 1153043564356943952) (lf 18144022454295)) (node (lf 103916399648923) (lf 8412634134196832010298) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 6789095450437302304780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326229) (lf 8560172038198548529174) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3490139) (lf 7231979448788838760480) (lf 1237127)) (node (lf 1026919682161262724) (lf 918821190502809630) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758963909) (lf 1022413881831981068) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 6936696425724523053070) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 810734803271188510) (lf 936839988132839462) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1144009971319816236) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1022413883174158368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2089199) (lf 1044923081459761172) (lf 2089199) (lf 2089199))) (node (node (lf 3825410071) (lf 918829990555516974) (lf 1153040264211398712) (lf 3825410071)) (node (lf 93089501971846011145191444) (lf 8486466139891008454702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1769682) (lf 1044938474623098940) (lf 1769682) (lf 1769682)) (node (lf 69826438225983) (lf 720658409925640214) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52228882882575) (lf 981896878013235276) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 8486529196882861523002) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376054815) (lf 8191093036038052151308) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 8191075029336124031002) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3457383) (lf 7969930276531855818784) (lf 1187975)) (node (lf 15503581351) (lf 6862999530218191224862) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1022418280012775438) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 7010555459613533536270) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 86868935032837) (lf 8191201142220318539824) (lf 3288473613)) (node (lf 105015105904783) (lf 1135009369000722476) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027648652) (lf 1022408385884373028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 999895880608120852) (lf 974899) (lf 974899))) (node (node (lf 50029859659787) (lf 837768495663366196) (lf 936852082760745020) (lf 50029859659787)) (node (lf 12416508055) (lf 8043618184630142189620) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038389123694614) (lf 140752723837016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 1153012774138593302) (lf 3162371) (lf 3162371))) (node (node (lf 87421577519247) (lf 117656670568534) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 8412697194487219961932) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530088606) (lf 8191183108030599725068) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3309873) (lf 7674701303260138422298) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 6789149504627947126816) (lf 1138821)) (node (lf 270361) (lf 1035953267681312868) (lf 270361) (lf 270361)) (node (lf 4228325409) (lf 1135024762163953750) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 828740400520003598) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3506547) (lf 8191147092427720228900) (lf 1812062219)) (node (lf 12416589993) (lf 9298077834343338311710) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 124808529051668) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 8560145012202737745934) (lf 2056363) (lf 2056363))) (node (node (lf 3422773267) (lf 112155286667269) (lf 8191291214212866113584) (lf 3422773267)) (node (lf 11879694504) (lf 1035953265466703916) (lf 11879694504) (lf 11879694504)) (node (lf 1071978771065127054) (lf 936845486160740400) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15638143161) (lf 107758314094612) (lf 15638143161) (lf 15638143161))) (node (node (lf 8043618172539877081226) (lf 918836587491065914) (lf 936857580318883910) (lf 8043618172539877081226)) (node (lf 1531963) (lf 9298140896832749518900) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 936825693675880460) (lf 14564384921) (lf 14564384921)) (node (lf 3293453) (lf 7305757412386998288406) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3539277) (lf 7674674284960909033504) (lf 172037)) (node (lf 55528357437477) (lf 1144040758250029158) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1144039658134306916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1153003977508569102) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 8560226089090658467876) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 9371981904228622581790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698504387) (lf 140752723296278) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 1044919782924828692) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777027746147745798) (lf 7516553223) (lf 7674701319752812838968) (lf 10256777027746147745798)) (node (lf 1466531) (lf 7527109347266800336942) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 1044959920468590648) (lf 6107586579) (lf 6107586579)) (node (lf 14020088513050675347548) (lf 7674539171474529533974) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022421519) (lf 102263507779642) (lf 1153049062452035672) (lf 18144022421519)) (node (lf 105015911211163) (lf 9371864826031473524794) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331803290) (lf 6789122472035066576908) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277079) (lf 8191291199919214952470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335879) (lf 3408225) (lf 855771896305139744) (lf 335879)) (node (lf 56628003266595) (lf 1035914782559272990) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 1022421578413490188) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 720654011879129102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671497359) (lf 918821194462494750) (lf 7010591507102250238000) (lf 10671497359)) (node (lf 91276186993368266130636814) (lf 981883680853491756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114897932) (lf 1022421579755667488) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 846766893925957652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 8560289150480558047288) (lf 5972893717)) (node (lf 103915996995749) (lf 9298140893534214635566) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 140754334236734) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 6493992586751244533782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86441664369572614550798350) (lf 1035940073541779532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810925) (lf 1035930176393625658) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 7010555458514021908492) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 6789194537325686030362) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3359083) (lf 1153035864554209312) (lf 1187973)) (node (lf 3288670247) (lf 8412526032412612132894) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 124804099964942) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 8191147080333092323342) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 1134993975837704197) (lf 7674701315354766327856) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1026932871938015276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 1022420480512458788) (lf 14966988999) (lf 14966988999)) (node (lf 2056419) (lf 855785088431357972) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845061103626) (lf 918833289090400308) (lf 8191327249606954909756) (lf 10404224882845061103626)) (node (lf 12819161239) (lf 9297996781644673400884) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881991) (lf 1044959923018727518) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 7231916392896497319958) (lf 3293443) (lf 3293443))) (node (node (lf 122606218076303) (lf 1144031962022789206) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216607263) (lf 1026932872743518284) (lf 69823216607263) (lf 69823216607263)) (node (lf 6376071249) (lf 846753701934104588) (lf 6376071249) (lf 6376071249)) (node (lf 3277113) (lf 936833391063072794) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 6789194540624220913696) (lf 1138823)) (node (lf 88521290481808) (lf 1135032458745249799) (lf 88521290481808) (lf 88521290481808)) (node (lf 4094042145) (lf 1026940569324912730) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 5682272792713718054926) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9597722763) (lf 3219847) (lf 7674674287159932289060) (lf 9597722763)) (node (lf 3154485291) (lf 963857189192777758) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 138004279394324) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 936826793993306126) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 117656670355500) (lf 8191327243009885143088) (lf 12013756563)) (node (lf 11879645328) (lf 126451354222636) (lf 11879645328) (lf 11879645328)) (node (lf 7583965261) (lf 96763667775536) (lf 7583965261) (lf 7583965261)) (node (lf 15571026104) (lf 114355383959572) (lf 15571026104) (lf 15571026104))) (node (node (lf 12684894349) (lf 963872583899070522) (lf 140750776664134) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 9371972909123995729972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189259) (lf 5903633720499123699724) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 8191201127926667378710) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3424599) (lf 1153022670414479392) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 138547525812336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 138001326563388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 7010456380421731205134) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 126452897726469) (lf 140748494962724) (lf 13758472331)) (node (lf 33538124849165) (lf 810743593928343596) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 1022425977399590938) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 792721498568917012) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671546515) (lf 138546786959367) (lf 8560172056890246201400) (lf 10671546515)) (node (lf 1482805) (lf 8486340039101441851438) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 855787289937690684) (lf 1728659) (lf 1728659)) (node (lf 114852565098911132447113276) (lf 6051252714582900473878) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52229017165839) (lf 1135009369739460666) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 963872582355566650) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369947) (lf 7674566187574735667212) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 8560289131788860375062) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204817) (lf 3514795) (lf 7305793446681575456800) (lf 204817)) (node (lf 10847144907794593103878) (lf 6862972508620426952734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 1044959917515800588) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 6493992582353198022670) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745353871) (lf 963857190736281630) (lf 8191183127821809025072) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 1135006070465789996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 1130517866417356832) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 1044925280483049492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780631) (lf 1035923580867362862) (lf 7969849227131725791292) (lf 10805780631)) (node (lf 101167217918116) (lf 9371972905825460846638) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232775720983) (lf 140752723689542) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358756543) (lf 7674584207470803320854) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282395) (lf 1135019265344110668) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091061) (lf 1144016568390123578) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099679) (lf 8191147079233580695564) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 8560081968405024210970) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3285391) (lf 999887084515459104) (lf 1253521)) (node (lf 3825541157) (lf 7527109338470707314718) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 140754333843470) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 7674674275065304383502) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 1144001175697211422) (lf 1153025970023153712) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 1144026463994478636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988943) (lf 1044959919126413348) (lf 14966988943) (lf 14966988943)) (node (lf 1859763) (lf 999900278654697492) (lf 1859763) (lf 1859763))) (node (node (lf 12550660251) (lf 1026919680013271092) (lf 140750105575484) (lf 12550660251)) (node (lf 104465954029718) (lf 8412634130898297126964) (lf 104465954029718) (lf 104465954029718)) (node (lf 118211661586583) (lf 5903597691702104670220) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592727) (lf 1035947767908483077) (lf 122608365592727) (lf 122608365592727)) (node (lf 105015911243935) (lf 1135019264605814860) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241853473) (lf 8560145011103226118156) (lf 6241853473) (lf 6241853473)) (node (lf 3391803) (lf 8560289133987883630618) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17248e48df70b924724394872322f647445b091df109e1df4402920317ae0cd40bf83ff0775480e15183e92405477e39191dea3931c8c1e183dd07be2f5c5d082a307d20c8c1cf87ff100a1de43be88b3109e1d543ab86ed239148369028c390e520ecc5598c3b0e46478461285c90b7a2fec35b874907860f741ef8bd717420a8c1f48323073e1ffc3bc88b30eaa1c34608920b828a165429c85e90b09478639481810bc64782902c6710f0222841d98ab318761c8c8e985bf0b8630945fd91dd8e5a06042f184ad0b6d471e29d874d8e5a12b42dc467187662acc61d87fd108e22bc8e38c39240a1d343388c390eda0f548c0474d8b9217346128c110e5a06048ee467198760ecc5598c390786481439186710dda1c3460881450e9a1d5c1f1920b0416037c1f68b60a41705ac0c08c250b7e16a23a6c70d1822051437787230cea1b1c3a68b61073e101406f8bd702fe082a338d2050ce23094396818123c312cc2db46718e461d44339875507c616fc2d391e10a5e2f5c3388c10a40b1c8c2e285e3184a16fc8efc5e918221c3429791dea4071c8c1cf83a30dde05ac3aa85c50b9217346128c1123f31cb48ee51c78ffa30ec39191c707860f741ef8bd717420a8c1f491f4a38f1ca41d98ab3238e30940c087490e521a142f185b6a3e31ca48f251c78e520ecc5598c3b238e2fec8f2c6b70e91477e3a891c98ce6169a8e3c5c9115e211c39185bd0942169c2d586ed0a5e30443aa83e323c22f5c2f4839922f50ece8f28c3b0ba20ecc61c91c9109e1df440291c6a39330ec8f283b318721ca43a48c3b23ca47c48e48c25076630e439485d10e461a1c35b8bfb094216f42d5816b02e2477c5eb51c9876630e439485d10e461d243a3867f0d021a148e48b1f16c20fbc10a91d10606204e45d84270eff1dfc40951c78e5230ec39188b9238e1d243a3867f0d021a148e891c916c1471e45c8c3b238e30928f8c3b31bee30e28e3c7290e460fbc8e887550eae2d84377867523d22f5c19a91c723e147a60b883a69bef37dc8f48bd6a39f475442a51c78e46471a6fbc7290e921d1c34286870d6e2fec58f8df7239e30928f4c3c7163d0ece2e8872307662f5c1fa91f90f02228490288b30ef21ffc90186e9079247a2904c73d0cda0e7a901c3c92405481639187550eae1b8c386866918221cdc2df8c25239b1cb48e651f987ea1c8c3fe88af0eaa1d5c377870d0cea30441d3816b02e230948f9c72d23f10ece2e8872323e648141d988a10f0222bc8e3c7570d8e0fe45b043b3a40a1c8c1d991c6a3df18542298634a38f1c8c8e391ef02d6482437186e70eaa22cc0c58779184a21242d451c78e5e0efc34c8b1f23a616fc8e38c24a4131c8c0b591ef0e6e19a433587571166062c3bc8c25109216aa1d9c32f076a0ecc5d0870724120f4c39d52098e5e16fc2e18c2517f612b48e552078e0e1abc90352058e4647dc1578b61163e1b1c3578757115e1e044509205065e2e84383920787ae1ce2902c72f077647bc8e951f78e5e0cd41dc51ef8b7e47ba8f9c72f23e5479661d83ef078630ec2e891e50e521cb43978c39184a2f5c0b891faa3cb30ec39191f717ae48143c088a107ba30e48f285bf0b8630945fd84ad0316471a8f2c3c323ca1cf2902c8af108e30ec8fb8bd70ba21c8c3aa8757066a1bb433986c716c20abc1fc83c102d616bc8f751f78786174439191f71872481445087810ffa22bc3aa87570dde19d41cf520587861c8c90088b30ef21ffc90186e923d347a41cf5203a3ca1ce2900c723240147ee39191fb0f0222848f387ff0ef222cc900c7550eae1b8c3348738a3cf0e8437491e6a3ff22cc8fec8a50ffd47ee39187fd115e0e843778754a3ef1c8c8fb87ff100a1de43be88b3109e174439187550eae1bb43868673182247ec2d78c25239b150425991cca3f705ac0b88c2523f3150425985b8a3ef0f0c1ef8b1f17420a8c8fac323073d47ce1f183f716c20cd48f8c2af077147be0c58c24a3db18348f5c2390c4d47a61518b1ea3cf0e8c3368738a3cb1abc58f51e38e46211c42487810ef2228445987370cd21d428f0c72f0e461d4419a86730d8e16ac5b0816b055e0f028efc335077d477625985410b7521e633e88b30e9f229443c46718de619d4338874f07920e7a3a7c5e90d8e2d8406f86730ce20f8c3a78145041605ac2df85aaa3b71c940b883a2a3b30c0c36383ed08461d4c8ebc80b23ab22c445751d38d5e0f5439e51d18d8e0fb43ab4df78d6212842de8725078e0f441ea8bd7174230e4397832f0e9219fc34286870d660ee41df8c2f07c605ac0bf8df70c1a2acc5b082150b960a7c2d58847109221343c087790ef621543e2887b0c12075c33e851b018a1b1c61d875f0a2937de157872f0e8237dc1e88ba1065e0fe41dc4df78d6630bc3a0816b0d6212842de872502fe2acc10a85cb208e16ac0cc8847109237dc3c087791016215443088b30c1213148e8876b1875474630683ef0eaa109c37182bb0c4d472639491c917ae0abc34d8741239f062c8e5c5b90e020efa8e4c72307d2472c3bc91c8a3970fa439187291166472c3aa870d182215048e6c5db0b65472e2e285cd0b66150460851c98ffe1ca458f83c705460e8c0b591c78a7616e28e2c5b92387151c2a48030a383185c366826f0c9946fe03f8085063d) (ReplayFast.packedGroup 6 0x224a995c03f26530cb499447e991621fa2994c38f06bd4c9e13a8d0ca61b4c34035532580d64c3405d5323a392202a990c29f05b14c7e29d8552908f211c45888550c094c7619a8378a63701dc03d8314a633222443353178b7e172493c463b8d8618ea3c3c8990f0e01aa41cc83900d54c5638286a70c1a0d7c1ae82310786188c39c931390ca226c453531182c2022a172c2e504e11ec644e87b0a5fb059497e4891914a224437a47898f1201aa3d3c89f0f4d4c3e03580b3261b1e443c24ced884233b2985c11102694c262398518a60f013c0288380a60b1c24981c89b1127224c37a4799913a1e623c8c89f0f214c060ff837ca5ff059c97ec10701154bee1ea83c912294be6084808a9807172460149fd93fa27ec04547898f12049443f87aa90731e1c44c88388f9722643e552f79446289404552f581fe022a979d1d708454bc60b4808aa5df0a8c1e783a2a5db053c0ae856aa5cf0e8c97385aea5d70e041bc811902c2051a974c72d0d9e1da293bc72b0da249da973c807102a2142972c72b0d921d927cec6091f3a211a3a1c72d0e854b8e39487428eaf1c942e48756a5c346fc96fc107043d20fe44d883ea5bb042c04552db902a201a437c88910dd4b6618182dc8eaf0fa43ab48af915e1ff43a9c7230ea61bbc1cf52d7a392228296ac6db06020bda8f5c72707ce05c496583a10cf647aa969c52f0b8e169a968c72702e2172c2d552cfa2de43b4966c10b0a56022418f52cb87ce476a3c0c847042a1e0442a8608a593229442b52c78e161b0c3a852c58d221bf42dc52c389661a6a932c85d24c94b062248030a57f1b4c34d52bd8ca21b6a95dc3d525730c0c21352b78952139295ac497011549be39791c5077e472c19d833d24dd47961ee872f23c91ef644e87bca46b48d403551c58e5e1a6415982b523891fe642987f8a56714bc2b552b18f021f7a94dc6bf25354abe35f875090f721ec33e52ad8a7616ca955c7210e1a1d52936c72f0e020cec19e926d0b751de63bc88a2a4af1c9425086ad24ad4aa63c088a10e714a9e255869aa54b1cbc20086d10ed14a8e06f8514a543114c272529b8e4a217494d9264a53f05fc943529d9016109a94dc8470ea21e0437188a10e6d4a664588846a4cb1c942d585a90ce6499294bc7230ead4a5610a8608a52711c48e0529187ba1cbc3a3528f8e421abc1ea83030e7a4a36213928b91462294406485d8e4222bc45987810ef22284424928a8efb1df442e528b8b5616a433586e70e6d4a260bf926787f61cbc93352458e5e0cd492252878e5e0cd41fd83baa4f31abc93c8750a50b14f429f803086371cbc2018768862f0c6c0408316a50705141c05281896a12c4018527fa49649f6391870b0d861d4a31fc60f0c7d49ee30b86cb08e2193293cd24b0e7949de2008764a4eb101c3b252738c2e186c138487990f21d4243bc78110ee19f2427c77d109d1d263978748a4e32294424526f897249b625b8030895712bc25580309d1b3a34424526b861a1b6a934c6510c7921b643688b4a4cf0cd41e052658dda1d42931c6190c3600c2419c8891065498636d925f91462294441525da3aa220292dc5390b0d49663f488b111011d261ee8748a4af22cc3bc8849115e1e0445085c10e6e1b9c2d352558d7e494e3918752a4a30c3436e523f866a1cbc1fd82af247d493e30a86b30c6149360a2837aa49748ec45752498e02162a3bdc7230ef521b644d886ca48f0a7c18282d88e9f1d3c33e47ed82060c723bdc29f07da1d6445b877b0fda0c0c16c524587f60ee23a8c7230ea1490e2d384d3108e22c44175241854e0c1c16c523f82fe0f0291ec847247722c4450523991121fb291bc7ed111222da91ac87f0f1148ce19c8703023a0dea918c03f05120894126522f865e0ee2916c32d06f548ae2b88702a45348a480f8287205948a614182852079489e112824aa44b185430c8454a447414423e905aa43f487c832847f20e9488635a8666a0bf417c835847720c9417e23e848320bd487e243848320c1140e281921f08e613dc21884e4a43f122c24684e4a43b1b2c254869aa4370144146808aa43306747614001801a000413f823aa42f014c248808aa42b1b5c83b5213a10a1d7c8445211a0561d7c81747c9913e1f22907c165043d483608181052049481608081071ba536be0cf819b1b5d208e44e88228e7f1c843fe88050f021df4450884f0b5216ac373866b0e7d47ae37985aca3c31ca43598744a3bf126c04551d18da614628e4c8b10ff9470e8e786049f3b22c442a4e8d8ef222ca6fbc14504152d868e185ba963f037c17d4a2b8e460fcc36382a70eae47fc1d147ff8c1a1c2435591ea8ce30cbc1b043b38e521d220d3cb1f240a30e41d98ab3034e4784612462f8c2a18ba0d3cc3b163e481461c920d0b92472439483b315661ffc5eb817f034e0f8c1de86870e91069e1d98ab302fe30ec9028c39241a17248e487290ce21e043ef8a2b22f645840f683ff034e2d840588303053e1d2434e82c6945730ec9028c39241a17248e48df68fff30ec1d98ab3163e481461c920d23a222cc3bc87ff0b9247243918a2b0546477c1e383e322f60e7c1d181ed040207fc1958175208e3a347ce80e7029a04cc06692038f6a22643ce51df98762c7c1f48c3b240a30e490685c9239237dc8b051d1963e)) (q (ReplayFast.packedGroup 6 0x14929dbc7310ed94ed635387050e6d4ece15993b1856a4a129d7c7110aa94eb625985b2a75711c428753a9895a4ab29d3c66125cd4e963648762a7471abc1ea8738a3c7478c2d3866b0ce61cdc9258750a74347fc3aa539fa3aa169c3398750a73b213c2d4539ba4961ce29ccc22904914e5e07f82faa5830cc49608552a72b1ce496b83a0a727209440c8440a72349c42d3538f887e2024035538da0fa41b42b08f54a717224445953898d6618ba9c3c0a701c14e162cc871ca7070a6c333538187b20efa9bfc27b0f0d4df615783b8a6f70c8c1d053798cce1c629bbc7710f354dd635a92a0a6e71b443b153718d664b8a9b7c4b325594db62de84a110f94c262de9308a6d7085484153498b864d1e3568736a5cf1ad49735325a47a1cea98bd23d0e6d1d1635b8744a62b1adc971530b8a5e1704984c4a10b4d4bf672e81b91c6d4bbe10a8606a5d70a4412852e98532199a973c4530c5d4b4e15383a6a4f31b3c3b15275907e159a921c0c7248514463468510a1a3434431c9198a48f10c423952438ede1dd291dc709268d486601a9324a4131c8498a51f58e4e4b9a8f4c7252485479e3909278a3b31c8490451d3803e4c228e5c721262d2d8698392ea91631cb45b048a58e42479a44fc72323b11dee363877a8a07014c281489d8e5e472a44dc72723d11b1639186c491331cb49a448978e5649d244ac72723e9223e023930a8c77183c31d42e580a20b92444c29725f9221e391923a90ff1c9c977487d8e4a4b4a43dc72123a521d6360924690c7066490c485f82060c7a1d1c727074518863068620847b00e411e423f807208fa11dc0390475111601d8444888300ec220443f807610fa221c03b088502de01a80b6817300d405c40b3806a02ca05ac035016902ee01a80ba826f011c09b4135808e04d209cc047027104ce0238132824f00dc09340cb808a032a067c045019d033602280cc81a7011406940d1808a034212dc04904b50976024825c84b3012412c425f8092097a095c0370255111e01d8446848300e41204129806e04a2092c0370249117e025845e88c3012c230445d80961172232c04b08c9118e02584628eab1c8c3aa463d8c1e18f23f0c8a50fc1209e45288628f1722c43c547c391621f0a00ac87f0029207643f881c8fb321fc3ec47cd90fe1f323cac87f0f291e7e43f879e903721fc413477391321dca40ac89910351f5e44c87d68f6b22643da47a991321ea23f3c8150fcd20d642f88348f8f217c3e34873911221ea432c889110d1fce44d87f29043226c432480990122082429c80910e920ee404883a90572024415482d90a621ca3f7c8530fdd1f6e42987da8f9f214c3e744a7913e129a3b8c89f0ee1206644f88188edf22743b747d3913a1f4a37ac8970de91e3644a86f48f17223c37a467d90fa19f2253c82d094d01ae3c6806a8f0b1e2c03547838f0a01aa3bac78300d500563ba80148eef1ddc00a47738ee600523b8c771002949a635e860f24d121262eb83f502e20e843798723074619ec37786750eb222cc45288490b5d0e7e393839e874f1c9c1d343a18e4e0e821d2c72707491cde39087368e7b1c8439e47598e461d622d5c7250b5516be39285ae8b4f1c942d345a98e4a16a22d6c7250b59188e30686228c4b183431246278c1a189a962c5e125d148be397922ea44f0a24913520d82024832138c05104e111ce02984728ecf1cac3b347658e561d923b1c72b0ec51da63958768849700fc12545b78e5a16da2dac72d0b690f0639783c08b771cb42dd45b38e5a16ca2dcc72d0b714ab639692ac8e8f1ca43a3422f8c3608ba21bc619086d193630b864c828f013c0a340e1809a0382061c03d018518c630a86308c671854319464b8c2e192a324c6170c91191e30b86468c8b185c3224249807e0922128c03f04a1093601f824c849f00fc1274455808211521dcc72f07710eee39783ba877b1cbc1de43bf8e5e0efa903c721240d18d630a86348e8b1ca43a252738e5a4b12912c05124e537460209224857b0af415c8dd08edf1dbc00a536981e603dc81b40a981521a6a9b3d367060e0c34566536796ca0c0c592536588e6186421a8702a6c71c0c091935e8a8b1a4c15a82b30e06150e2a1854500614d8682691730c0645e29afc6930d2202bc9315301a6020de29aed04d226a1084879535b8356069405080c2a6b30abc1fc82faa6af013402882f8a6ab1aac11c82c2a6a70cd41fd9282a667014c2c446c58d8a1c2c3ac459787264cca09ec13d0b2d4d462ca871ca61300ac25a9308a69f12d406d80aea69b058c0b0871ca69712a428a45978b2e16229a4c53b0e054cce1c8808a9f9b3f347a781c31cad4b262cc8718900f201c40a9332a5531c8495452b187e64ac2451d2c911454ac636388af8e4222ba3fed2b10ff94d1e30688610fe2188c1a8864f07061c6a9a2c7050d4e1ce63908738a6870fbc93f53418fea1f9644487e4a67f42b4786834722694cf611c8942a67700fc33841a1807a0f0c0d053398f7a05da39dc7210e7547d615391f4a47714bc2e985a8915f1ce491d88aea66f174c3a852a9a5521ff299ac8ad0efe108a93fc72124fe1ce2997c239265d4cce45d927ca6630d44433c86711121fd2997c7090c1a1aac181829f07a2188c161932d90ca226c3f1532186064c82449c89b0a5a) (q (ReplayFast.packedGroup 6 0x44c0e594570ca704941aac7a90f39047e08f870280b30164805949920aa0d5482d9223090e120c829904f0a96194c14494a120b6120c82792231d8a15cca47d24719b31b2c32347cb82220492329d22320b6120c8278431090e414c0298ec5007e526c23a8cd719b2022c07f8e510a5211543168573248e1b2c278869b044e1c0c19682488ae7526482a80670aae15dc2bd90591e920444a4b435580b2402c14a949920aa335c66c857320a211dc827854b0c561c0c1148355049915ce02c900b2932415423a8cd719b2523ca53904f0f9615cc32987028ae7014c38085730cc24d923e5c05920160a54a4d803f242e11fc82980ff1ca21f2c125465380b2402c1aac35706aa194aa53c2952932415466b8cd90a9618ac38182290495523e02c900b052a526482a8cd719b2523c827854b0c561c0ca4ec2290499523e02c900b052a526c01f921708fe414c07f8e5104921f2e04780592016526482a806300d211d466b8cd9005e0884112822920321c0c167857320ae11cc2648637016a527412d4653a082106c819405980b23b1221dc06700c601a411d87cf0f5a1e5c05bc127001602ca02cc43b00b20aeca4d8653087a02dc8288477209e4ad4027804d1e923944088808f295110f60338063001a0044a5340b780b210eca4d80530576194c95a904f08ea022c00c801d29324154033806300d2523c3d581250256002c0888113068e02cc7a48fc920661e4c2bd87cb028e11cc1b7823d03de18dc80c843d016e3942a47c06300d21e543e680bb087a08f2329c06700d20a3c14d90192066088c1a3812b291e08ea21dc0590576019c031806908ea416c9118483209e10c4762843b0f2602cc05d800b001a12ec09284550f5618743e6823c8877120c8278ec50082526c033806908ea1ea43eb81250256002c0088347295a40cc329921b04ba406202cc2bb00b2416c91184870906414c82780ff1ca2023c2188475295a1874294845480b352c4827847f20a603fc728808f0576018ca5580812962413c23f905301fe394402c801108ee414415d806908ea08f430e843d00ba18dc32080b720310176040866680b3023c23b90510576018c03480b30f261e3c3e5879900b208f411082232032190413882cd290d016623b905100ba016423a861d08761dbc11190192967190433354b1857652c4005808f1ca203fc829806700c63b1482b8125098e1eac3ca80baa9630aeca4c905500ce018c66b8cd90a9652a4762811101663d243c987a902560d1c819836986d21c0aa57c3750e0552b603180692952004411e94ab8f961e4c05954a980ce018c76294a781665296a118124a947089c12554a189f63942a4fc113024902de0318069059e023c12d80b7293b1e443ea549b8b364154a4cc47b20a21214829905709ee17c482c54919d8a0d1ca485497839e525644787b329271e9c092549180ce01a411f812b291f1f3c3d6548d8f4a1f4c12e547f811e51faa45c7910f355226762806700c612ec26f8db9011e0494a1180b4a90f023c0675485839e04440669453a8a61e72a3fc0cd28fe1e6aa41c71120b9520608a8179026a1ed43df547f8f2202d2a3ec091016605e43de878e8ea747548e48752a8f7203440591fd23aa1d4aa3cc6ff06f951de39386eb10e6200c45b87528dd71bac3789475a4a651ce8ff839ea8e3498439b546f86ba0d84a36c293049551ae0db814d28ae0454a34c79d0f6a04d295ac0412569519e5bb83c715bd51961e883c515dd518e04f80c2a8870f24a215461a2ee45b42fd9044a8bf4c4c310545d8dde0e7aa2dc1150265516607480e72049515e04b80cca8ab03d40758e4aa8a71ed4099545184460972a27c29706295136814911d0c064452a25c5430b0918ee385927d10da18eaa24c1230061511e15382dca48f122c9234c039806303aa22c2eb01fa0c52a21c3c7161151061ea83c907a62b42a1fc215287b4a5c8e7d1cf0c1150ee22b856ea7f71cbc9fd5439a4961cf2a0fc335283d50de18082f8a86b03ec74554338d9650c6136864ca85f049ca16c7a70f6550ae0e18e50a8530d1c6db5427866a0dea917c2af245d50961409234a8030cd41fe94012805508e3ca87aaa8430c8c1e283a0a83f0fe4a0ec2af0781211691a88450b25506e3868754a83309bc1c054178d5a1cf2a0ac119028d504e37694118ce6169aa07c3eb251d50361c793eaa81722e44559409a52e1d5433486e30e6d501e0b883e727fd5016367940387fa1d92a00c68f07814ffe1e488a4a7fb0f0c39d53fb866a1c0a9f8c851109e4b6c45c93f0a7f31b2c2388644a7ef08e43848622a7eb19ec1d353f387ee1d529f8c3f5252e1d5433a86ef074d4fb61fb93eca7df0f3444a53ed8d8e4a5a9f5c32d06b94fa61c1837a912f1b4444b53e7866e09c29f2c38f0e394f8e196838f06b54f8607680baa7bf08e41a853d98d5a4f629eec6a70d5e2c62917c3d9245d0eee1ec83ba8a8b0cbc2a2922ea7b71c1c9a453ab8d964eaa33bc6770b4d4f663578afa87770cbc1dd53d78c9e191a9eac78b11414f4e3c3879ca7a31cfc1d053cf8c9e18c29e6c08308a94f2e33d85aea79314e42a753c7889215329e2c07f0a554f0e197835ca7831e9c3c153bf8cd61cda937c18b24dd1d360c5874ca77b0f1c15183a2a7771d548e78606a773228c30348399072) (ReplayFast.packedGroup 6 0x4e1aaddc163282956e629c858aab6f00f4080808aab6b042c18f546389c2518aad9c4f50a021a6aad8c4990a5556be23b842f08ba10fcad6c819104956ae3678768ab530f141f28894ab4f0fa41518752ab4b179c93c55a38bc616ca176c2e305da1a6aad0c11329910b2e017846d04e10b06160866d0595567e0b18579028d08ee11187db0f9e08eaacec22300921e0c3c287c90fb608ee11d830304b1566e024847d0c721e143ed825c8afb15f408e8146ab3309d4111823eab2f14e4acac5950aa1564e0a58111038e52528efc10b23bd34be04b80ca9a2b564c68a84211a5d564e20e841f1a2156460539262a8d7039ca355479809e0144a3c4c93992633cc697834b191d563e0738c74ab1b1b5c66e558b868a055409355898296561e0888132a64f04fc9af4cff90ca2132677ccef264e33faac2c7ab0249560e07c809f01c1560604880b2992756046498343191156061a2834719ed33be140827b19dd34366868782816f1e9c05b4d0d8f4e04aa681cd031a4a09dc6864d03850a09ec6814577891e15daabfc7b7026955f636b8d20aac7185430d9562aaef47243f84d6b829a04d206bc0d70a2935866b08ce32aee33826b0cd610c0618046b54d619ac617fc6b0557b8c2a186c14a824caaf3171c29785a89ba34c546e8555d8c2a185c9c192e92ab920b641687848aef185c30c857708e555de2fe8cdcaaeb1bfc30b861b06f60df42028270aae733fc64e83471a6d55c60358809088d55be0b591fd284155b6249810509be14aaab5c8b323fa0e82ab4c1e306f5559e69b84211a4955966718d3508423482ab1c293049955860a9827b2979557e6688ccb068e3212aaecceb1a761084694555b8c2a185caacc087010a199aaabc189030a00c2a6ac6cf0bda1da274ed323084d39a62e68bb88c87011c3218e3698ff19fc34382fa8c87012c0248e9d1cd231fc32086430e32535438d4c7f809239a40258e9d009e31fc63e837506de554c0258e9d18fe4e149b2555589661452aa9c57f0e0555461128248965f1c1c3828b2eaa9f0cec15983b8aa9b18d414a862eaa970404275554981f64e1a105c04f009a082aaa3c19124da0644aa283c0a4db1c0493655458d320acc15a88b0aa8714bc2d7554187fa1da2a9fc29304a154f629c8702aa731c342979538aa774e6c3a855398b7e478aa9bc1cd1c9d54d60af814686371b3c2f6831aaa674e8c92f926aaa631dac98a526d8b7612e493653378e1a4cdaa97c51b0c9e1b6290ec617243954b621c8620aa57475496355298ca21af493555278bd205142c452ef8b964bbaa92d2530cea0e7aa91c30d058549ae352926a90d320d44345521852a0942a8fc53d0e32547624b8454aa371afc1f49476aa330fa41519474aa2f213c455873caa2b05c4a105513a646108aa88c72b2a1f0cb4381550d861a108aa85c6bf0d46542628f86d8a99b0a8c1cf53b18e0253349d883beaa0f12b425b8454aa0b10e4276550382d617148fd5501904e220aa7fc16729fb042410f54fba3aa494aa7cc7e7111953de199835ca9eb14ec2a754f38ca21882a78c38f245953be38383cd0e7153b60c891c6a9d749743a854e98316471aa73c51f0b8618122a2c72f0a89539608d8163028e15d4a71c3730e0553862048146a9bf14ac07f8518a9bb070ca3f54cb80ce01a41c494cb024d536e16a8258a9b30d1c11d54d7a43a11caa6ac71706de191a08dc11d02361c0a3d1c82b0f45534ea5f8774a9a3058c2bd8146a99f044409344ef8c9a199a273c4ef0d0a139aa66c33b05660efaa65c7f90f59532623b842f024a528421f54c78c72096aa62c0290185530e076803502a604ac3d58795246a530600280b488c718e412d846310561f72a5fc7b10fa604cc12c81ad059a0382a5ec0ed006a011c0888788a9771a1c34c84ea8a2f126c29545118a22145aa5cc6c90ed152de3c287ef06251d9e2048766a36f042c29550d1a1a246daa5ac4d90a5552c6099801104b152b644b8316a95740bc2fa9126a9530c3405954a7a2e6106c8a6547d838e1684a3e54a190121ebaa4dc157293d52668e4880b0849525e3e4823ca923446c2f99126a8e31a84a38548988fa1e1aa42c6a10e0e0f4c39c5249865a0de2911c14524924a0a82cc6cd04de191a80cc42b0db6402e432880e89b31364270869a9ca309fc01c8047029e48d22b9c05f00c213e63fc838889e3152c38140638296521202cc06300ce526c02c902109e2042c07e810320a639446dc8479011e414476290570ae6131c05a87930f1e1ea43cc8125019a043c08881ad028e3d22278c0592042526c23a900b209e120c23b847f20b641448298299242e00f480c84f909f613c427686872442190417f8318a033402c827847f292e414a805c0592042526c020900b20a611e4243905120b60a6490b500b80820164810949b08ea402c14c808b009e01347a48e511d8a0444a44852aa017488c80c84bb00b2408423a80412936014c045829120160a5c81990591b72019c0318ec5068e04ac3d58795016a023ca50501980b2408423a80412936014c045829120160a2c80c8223052e40cc21884550c3a5242a4bc4750a55520e01580c2a0ab03e4a31405980b236e482c94992906415282cc06700c6416c91184870906414c827810509be3b1427b84fb20b2394406180a11f92)))) (q (q (ReplayFast.packedGroup 6 0x5c461f5950cae1f491c287550da7464a2ca86542fa85e04cab86c30d21d95c2e19a83fd2d9d5c261f195fcaa1b0f54a8657078c9e1c7a9e9c48727a55ba630796e8ae0b1f6c3bb56a5866e5a92b81c2b1055a00c2b80c4b325455bfeb218880adfb1014a0c56fb882e40a2b7cc3e5054e0e8ab7bc0b109cd5bd600a87b6ade71504381444b805e112cb5856f1867200c2b77c5ad0cf60e8a961c6d325855bb635b9686add70dac17d504b883610848255513878e544ca6653d78d8248e4432887527ae49aab74c70f26055b9e91c886505b21b6c9ebc25327ad5b963648646adc70c3421356e18da2101c3b456df897a1b72b6ec4a909d55b4eb698a8b07ca29aab6dc02d032d5b6608f8196adaf0f1c58956d595160f1c52d56d387ce0fac5a156d1a0563f140e38f42acf7394c0e78f4aaa8b393c7a381cf209149b655c830714d540ee72b8f4f039e41fa747ce8f1f3e06fc7144e8f837606dc7474f8f9f1e40ec7a281cf1c993e3eb3d8f8f037e389a1dfd54524da0efab67c3c10d1e1da2b66c4db09c61a6aa0ec40128395b2e36086daad7f1984323563787f258dab5dd6bf2d762c9ab13c4872c4d58c6029846f00614d4e1e89630a49b0cd492693532d930a3413845bb8d1a16eab63c69f0ca254a4a8093f6ad8b146c27356c382c6051ab60c299063d5afe186830316cd09ae366826b045e548432356bd809e013410456bb860e2b3ab5cc6a5058d5ade27384eb008212aab5ac4171d7d5ace07e831ead6318d4aa68248a5570fbc2ec92aaa5471b4c95156af855e0ffc1e056ad87de175c94b5391a66e14bc2e9939111655aae935887711010ae698c88650c460ae436d56a982c2051ab53c64f0db55a961568269045d5a8e35387050c45591e3609646ad4312dcaab85b50b6e152425c8030896f151c25b85b2ad3f0f1434f969d0ffa5332b3cc3d106060a7c9aa5403a8061a3cb3c569d84720a8ca9152d58d9a4164137864f25a959ce45086752ce547d62eb8171252e1d5433a86730dda47d295ec30725795a6e903924b27d95a6619a83bead2f1b1c183969590264a5ab49d3552d231f9c456539ba736494a9f7d4ef25ae4fbaa66c32307965332a5ac105296959de30b8702815b1a54056423b84fe08eab05c1572c15573623b95ccab3709ecacd551f8a96547a9b2c05326c947a625091e8ac9b0f14b3b547f81da51fab24c6a12c99591e3509648ac2f070cb2355a7878e569ab0ac0eb2c295836912960cabaf03acb0b54dd81da575a734c5c91cd152f607294dc8dd70534a5e466f8cde1baab34c1512cd1597e0aa965ea5f3013c97c568f81d6515ab46c0eb019956fe24195bead171854a87568982a60492a63c27b298d536613f94d8acdb040cb36568787be0ecaa31c0f928c5572624b95c8ab4712ccad15685871e4922a43c0e5290d5a0e148824aa8b303aca2c545581ee51529ecc6a127b14f7635093dc911f052c44742e585160b92b40c29710bd190e0228642acff1024a6a5227807e489ab3ec6d301be0bfa056c11f015a065ab3dc1b703763a0ab3cc3fd23ed595e1999656acef0f94a8995a8aceb087410d808aace747241cf5671895a16dab37c6690cda51d2978c29725e1520ea418454acdb0a4418f566b890a03dc3ba56698ac2045409b423d844608f2179c2b105e602a2b33c6d30a25599601d88150f0e002421f566381fa4e1ab30c68f0d32146221ec43d0875597e1a3812aacbb06c469751df8532477ab2dc0ad01561a6ab2cc1090a5558a60829628acaf0cc4018547f837e51fab2ac1090355594e05180c2916300bc12541939162064c01856518d5a12842e084cca5f3057c97c564f8da2102c3b2564d861a4e8cb25d25f0db9592618386daac8f570408a945285fb1e643d880cd001604ca17ac2fd0d1e0bd216ec6c105b959161fd83baac87183c35e8876ac83198482c563f8d660ecab1ec8bb252d58ee4549639a632189ab1bc33526f958d634f94f2ac6716e40f085b2ac6308e484655878222561a3e5c14b0f9516062c08146ac5f1e44aff44f989f21eb2b16c0850102087ab15d49308b958a626f80c2a927524c412446381c20b342315627905a1972b12ccd908e5588e2639621811e58828f7c6b523dd588607280b4ac3f088c12c561d89b2030ab0dc42f08ee10fab0cc48f0115585e26394dcac2b07240665613a7a60332090c08f00c5047e090811eac23012c3c4560f82ce56dab06c3390e05582e2c9949310855826217845cac0f059c07d960583d6087ab01c0f1098a02d2b00c0f1098e57fe04880b4abfb179cad555fb8536022aafcc53b0b7157de0b380fb043d57d60b3821eabe70394264947eab0f052cac355f181ca51faaf7c4c5299157b60ed9414abd7078410f55e9811e039406655e782ce04240d6821eabcb046c0a355e382d2486aac3c1250f4a1ec4ac355e183de56eaaefc3650e05577614a9216abaf1e4440c95d6abb714ec2da55d9920223fc04555d7899210fc00780b4a913012ca4455d58032008404555d3802e007c045457983e615e205bc791016d574626480b4ab9f10cc22a55cd809610bc9c755cb837635aa052c153293d028e05180a50d3515e62bc95baab9318ac22a55c781ea03ac72655c585aa032aae1c2892aa157060e194568f1300dc3c455bf885e18e422f55bd83ea) (ReplayFast.packedGroup 6 0x52145b9934507865032b38c6bf2721102e25997e0822f2f5c08b8e8d178d045e08b840b24162ef49b6884f117226c45ed95278bda4d2e3b59278a3cf17b493c4117a4162ef45d8811723aa2f5c4d88bdb2a62102a4d8c5cd0cef1c34957411788162ec498a88811016045c3b58bdb17ae1afc33b89ad8c9e49ac575475d87da5a5a33bc58d262a1dac5ed8bd70d7e4b9c5e7869f0eba180c33b86dc8ebb5cbc5eb91f1078610ac33bc30d15d5045e2058bb1262a045c3b58bda822f2f5c5d8888108161afcb768aeb16e649ac08b864f0e12600208bd20b177a173438692af116a20fc5d891dd178e14bc2b388b324e21afc440880b10c2102c0d689b1135a1d74443867710fa045c19284a3094a5a8a3aecbb123e20f0c4d68aeb0d4a0c3493586dd0c9e180429192e708562f3c1c3838504725734313440b97b21d742058bdb24162ef438685cd17ae2bac35f83d523cd1d762e185bf176247745e3440b97b22f5ca9386a10bda49e4ad583e308161d7459f83072ffa22a491c88652e96147c5d8934b018a0b7414f8aeaaa4f170c2df8bb12ce22f1aa25c6a117ad37de2df93b48b0b0ab4961446b828a5ffa233c307084d08260a285e90da6037c2028df704125e84235826904c6600ca2595270b0a02ac233870105f622241bd580382ce022c24784990a2111ae20285e924464a0cb3e846b05625bc2bd0c0df0da6042408397a08bd717ac20495aab0034b9c5e7534b8a364d2abffc5390b2a1612bfec87b15d55fee287851301be17baa58c7b50fae52c2bfcc08f01955fde24a8041009a03f497857f58aea1c0a89dc41922755da6bb4889cad4700543e08176877b0abc0bf83bca7870f649e152bf855e4afa989d6a326264ed2bf9c86510055fc60888788afdf493cae18646afdb0f7c3a351f587ea47d2befc7292a1d1106241844088971ad422552c38e5a4b0ab0ac0972c2954e62e49538af2b1c2cbca418d8d260632b80c5e32e014fde35593f6913b0f740c597df11395fae90b808b009a1442a69c04929a5118e13d8462ab3b00e4ace44d3894216f426953318d564fdc11c9330afd309cc12d57e78a3613aabf2c6b32e915f8e3fe839eafc3037c8e857df8d0a0ecabeec8570c095f6e35e86d8afa3025cbe857d98872193c9c457d7854e0e7abeac3c506a15f4e2188454a7eb47f493893f4afa3070ca4057cf8a3e1a8c36e57cd8d7e1b62b93c6a315f9134636c972709a14fd69fa85aeaa0f1254a8357cb8d562e72be4c51f0c095f1e24a8552af8b10e42a957bb8da65eeaa1bc6d301be094ca1b51f5909247fc8fa57c38bb2301abe0d2db11762014427852f0ba61d6433985aeaf7f1a6417c57bd8b924c22bddc0df05f15ee60bd8030af6f11c42c544af817e12bc27546978d2e0beabdad66f27355ece14f830505895ec6b18864caf5f1a8c18296df05894f5630693d527695eb6027804d04053a360c085b6910f221c7469336af571afc99b467d8d5619f233bc7250ea222d433b88b2af531a7c18293f72f4f4cb49aa486790ce0d4aabbc323054608e41d2957706a55e961fa94cc840f1714103547587e61b1c1539474af470c1436d57a1a5465e7e34c82faaf3b4724430579ba3fa5332bccc6cf0ec949d693a88b4af2f09a41bc5525a3aa4724a9257958d8618fa958c3cf05461abc958554fac6e553c13853e9825a4fa2bbdd77b06bd5e4e19193d529dd5e4634f8872af1f06940d580a1032d5e362ee96e0ade30cdcb78578b8302177a8fdc3e923f547e6ad387de8b6f12cc2f185b68bbf177c8fc578986ae1c0a378d1fd0de21d3abc3c6990b715e160c591f2af0700fc1b05781a3925332bbfc3ed24e55df68108f75036e39babbdc247048a09c26fbc4051bed5de606f82f4aeef1ab49f74677a60649c433b577587ba4a7a928c6a524a149ce36392528a8f49cc2a385b8aee7062ca0f57718d7e1a849cd576f87a2227a69ec801116a5492337c6790cdd33b66768d3cac8b05fcb22576d8bc249e2bb5d28b08495da60c591c4ad9f460474881cf1f4117962f2840303225b3aa8ac3e72a295c0e1f3839eace317940c096708a930f9c1d145478a8e1524b81869aa6fb0cbc1ec937caecf3a547d381b720ad5d962048768aec71804889542f8222052ca17576188165352bafc12d0ad55d7610681a2aa0b02c4a82575b87ba58da9bec40126f90e36196838d06b95d663648644aeaf0c1cb6557558a361442ba9d67f14f15d461f28883110222348fe87e90efe511aba7c6b30c695d362f694b8ae970c1c36086dcae93010401f8634ae8f1714b7057458da2102c3b4574387ce0f94536418f895a13aa0c6c33507f6499c0c79307031a498a1ddc17f07755d0620292d4ae7f416459a573d96b209bc613573b8d961912b9cd6570e051bc633c86f1073d5cde32797308f2f0e243cb80b4ae6b193cb975733a44e0d7ab98c38f0e3d5cbe1c1871eadf75bec86e44418c3e1102b96c03d03454e061979380ae57121c3c35729853e548ab93c64f087218ba3cbc7f90f2d0ef61ff83bcae4b2c743288b22ae47012402282deae43193cb8fc6b50c615c76b708b54a7a7515c0ac93d2ae37193c82c571980a2014c32647d984b21f643db5447860e1b04b7c94470362109ab8bca59060629a2b8acb3106062b72b89cb1106062d52b7dd6fb21f1)) (q (ReplayFast.packedGroup 6 0x61164cf9831135626ec34f805300a2013425493150ed61c444e1864b0d7e26c408b88b70ca22194bab86d91296146cb334fcd842a3f32c18c6b325c61c44927938907661854394802300e613c41ab8248904f1a9c38288270ef218849da84390b7e139425689a2afc3194408b55dd8d925c62933d2a330625f82926c30725ae5d2a19dc03f2bb900460938011047d0ad60a285e907f6499c19d82b5249a150cbdb57858b9a172460252d9853e4b620c8d8472f0a06422f2c04f00a6162a0c8c5e5308e0644c2285cd0ba22a7ac22cabb0b9e5e1460c4191b08e17942e281ad03220fecc224191b08e06442e2984b0416551c2e691f313dd612e1fd9846b0934ddc06658478bca2f7c2e685d1177e5e2c54445e5a58a10242f28a890b9e47345df45e587fa4b122ddc1910bca1c042dd584597be2aec5218a412a8d4fce1fa93f323fe4b4ac21c4a30b5d61062ae85611f8160fe26395f0ac33014cb0c583d8a8226b2c1dc5e12dc160e64599837a3fa1ff61f494cc85bf56a43fe967885af0b7c33a82d6b06b1b1c45757c18e1a5f029a3c5c1268d07c61bc81f106f956b6ad68460b0671b3c28c43a78ba614bcbe093f5074e22cc33a8758b0631234239582f8e1a17643ac57398dd21ce225cc72d0d2212e4b9c52ad89661784956582d8e161d6206dc4b501b61462bc8c60d2f214aa63fe83a489af4aa41d244cf89ae19ac267582bab525fccbab5829a6324fdaa39c2a3079e0fa4457c8af30521ba4a395829a4a61b8c45758278d421ce2c12c6e9074919f63068727054619f2c11c84f1172214496d9506a9f70a54125433b86760acc1e052bb8d8e4aec945880b0dc653ea744ce89208206dc7ca5821a1ca58dc18b581f9f4206dc748581d889a154ac0dc5ab0b5219cc3768758a79f1d049e786daa3c714bc2e9870d23c56066147837eb02f028401858158d8e0fb43ac56f38e5a5bcac09c3c7073d604637986ed0dce0f24bdac3e92ce759bcbda96730e71603e8e0826f0a160bd2c06c03f06bd035e29480d6b0170c3452458098bea109ac03c51f0d465d2a96bd00b084d16ee2dd876890ff0f3c43f92d726894a2e9d1928b25756016841875f20fd5ff64509344afbf0f0cb1b57dba212187c84d539b87ea0f3c9cd578787920fa49cd5737859203bc16156f7adee182407980ed058d5bde07b80f1058d4e7e94c939ead2b062cbc39380ac73094c5b0550787d2503aa2ec6c707da4a5a925d24b252d512e93e8116a8675edc23893ab2866050c940540fa52e1d5433a945c8a0b1a6428282fea80f03b43cbc2170f2d4eee35f9296a75b0c1416e525fa4be4d1a8f6c5d526152f6e32897da97b30854a074bd79156501a5e7c04b00925e525e3c5d115492bae2e88aea97634ef41e383031d392dce45488652c8d20b6350975707925d4232fc82d0cbd2bae10a83ef27752a1e28f91c2935f123c23949ad896617842d94117935a2f1c29d89af022e2f643828bcf0aa62bac22986af07aa2ec42e193ad0e79045e4d789ad178e14ecb4a858d022e2ec4b76855316e6114c3848bce822f26b45e391ed17ae26bc3718117150e08542f08bdb07de1d5445c877d289547b64d68bc70a764ab425b854f0aa65bdca834bd7935a2cfc5e349af935a2f1c4d78b3f8b8a4dba4d7d1ed17b226b45e3853b135e2dcc4d9d6870d025f7a4d7c9ad178e14ecb6c89ad178e14ec2a989ad178e14ec2a78439167e2ec45eb851f15d61ac408b8a87042a16344d7860b179e216c11c9638935f26b45e3853b0e5a26bc4d981850312498c381844d2de12cfe4d68bc70a761cb44d789b3238e06140c4855324c6112459f51ed935a2f1cb9b8bb10a7647b42a957378b864eb49a4572f8a765b629d6c8ab0efa045c5438215135a2f1c29d854f0b1a181c2e293acadef26b45e384b3135a2f1c9b8853b135e26cc2dc95570c2a1c4444c8229249d5b6625985b8ad2b26b4a7a8bc6a897512c30551ed936626b45e391c7135e06140c492630a761cb48f68b7325821c0a8f6c453179e1a9c1e9934511524c648f653b78ef24d229d7c4fd0d354c5e35685bd0dda1b8c98b9308935b4ebc5ed89ad176216f408b8a870b9608541f793b72d29502e2de925728161d5442786ed2f794ede42b885524e24754bde86ed0ea94ebe4d68bb10b7a045c54385cb276e1dac5ec8bd7042a5ff428f93aead2b1824a25c51f17ad4ede5eb89ad1762147c2de8117150e172c10a860910ae49c49b6972ea75f228c3044bbdacb65b624d6c117150e172c10a89ad0b7e2f6498a91f107862bac3b58bdb17ae0fbcb4a49ad935a4edc3b589ad022e2a1c10a85cb17b24ebc45488a111564c643f292990efa512c97786090b1a146cb9b8b730e0e0f4cb7b8bbd0a721c1c2a691eda3da2baab7bc87d0cf62bac5eb91ed061a5bdcb5c57378b1a155421c8453179e1c14b9b8620b003041c18f53b7822e2a1c5ed83ef135a08542e593b717b247c41e18aeb17ae5a5635f830d2d292cfeb788702935b4c545ec8b3f17b626b45eb4b3fa62a2cfc5ec528fa8461f2a59fc117150e0854bcc889707c62cfc9478aeaa4bf497cba557a1814e065a9d7d3b5179e4b9c22993aea3db10e422991ed179d57ee24d95faae5f56945de56979d4a06dc7e049ad822e2a1c35f96ad116e22cc43287792d2e2f3c4d692e6ad2f) (q (ReplayFast.packedGroup 6 0x34541868cf399e6297410a8ce69a2b349468a8cce9adf35546b68cf29aab349467396bb083210146aa4d6d861a333c2ff8d208a9b0d6c63e886b0e2a1c4c2a68d1d9ada35bc68e557d8c2a185c97b95692cea264c4a296c7146d55a64e0894313220f1c18693408a9b21ac63e87130e2a0d6c37e8d292aba124c2a6555d9ace34646b7c30d19e534a62fe957d1ae531f643586150c2e31f49c18717093635bc6b485fd1ae931f6435835b1af60e44679830d1a525a0418f80fd18c2042c0838c7d1ad233ac28f82152be121ae37f886b2ab65c94ab4871d2fc212741bc837d19765572680cd011a520aec6304ca19a0234ec1a38ca0b09b0a3c91257b18dfa1bfc37b81e503be4d8aab4d56910d55c9630a861700bb020c02e55758be23382ab4c7112acf1bf42a755098d7a5422980c6bd2a65345630a86171a2a194410a8ab69a2b08545584cf38c2a185cb92486b8e3e166c68a886b19e655d4ab38ce701f61bfc10f81e92ad133ce38f86ff0b2a1bdc30b859926ca345443594790b361a24348984d0a3233cc18f828b06fa4c042bc85ef238e56c2679cd252ace5aec67397b119e6087ac26c10b021260c6ab38ce6a8f31a2434885129a2b1bfc38f85950dee185c2cc93650b3616341ad8d150d121a4430a8619163a1a941868cf708aa0d7c5cf98310a260d6c30b861518661af428d86dd1106222c8fe877d0a36185451194790d121a4437f85190a521714045860b042a2ac40c6930117aa098cad48b5eb0631a041ad8d152b1a1c7c67b83b30c2a18642cc8455163a0c342ca8c0f0d22613427598312aeb55d418b584d8c2a1bfc1af8b9f144651e437e861b0c32027c0cf819d0062557c0918215027e2ac2c18c61501fe13fcad893a91a46171c611486b86b63454ac686170ca22c8c435843919ef1bf42a9486b8d3e185cc188ba30e120f4411c862719ee21ac3f3969d30970f7408b58318dfe0d7abeec6d71a51345630a861b1a2a093aac6c76d0e35345630a861b2d063452abac6ff05d60b9c1bc4d158c2a186c12586ff2aea0e34040828906f20df465d8d1519aa334420d8cceaaeb0d6c30a8617309e558c6bd8d29061a5c92ab1c6150c365a0a679c6890d261014aba81e305f53296673958d199d0d6e6528bdf19e62e9cab1835b2fba1a043b683db07655f7630a86170e360a54bee435baac633cc5d38ca517be1bfc1ec835aaac733cc1c78ba699e70cfc67995633062185461b8b2704723402c18c33f19e6558c30a8c37194a2f7c59383d1047233dca24c3dd0ed933ce6528bdf19e61db419f8615186e186c593824f07a208e41ee8cf699e732945ef8615186e1bfc38d864f2fc20de41fc8b67265e2c9a65dc1e5043d3296c259449067e60c430a8c370d221bf430d8b27049e08e46798cf719f65f8c665819b191216e465d8c2b0b4205c467e8abb2b0e079c65257e385460c8c21084172fc64d52c25d449174e612cc26871b309f0f7c3b6584d974e512437f835f0c2a186ca7d584ba8921bfc1ae5449a8920c041c198310c2a30dc1c78ba7164e4d061918709054608e49aa934106a1611e24a854eb08b002cb445449870660c430a8c371486290434486fd0d261bfc30d8619071e2e9c3848323164e0b7c151823916ce0d443f891c9299a0e941f183e702d60bdc17d8abb06de0364a24583384722c9ac18c3c7164d564608c9590afc3185430b828f2fbb1c7424e8666af631a24349826305f15ea61a2834721515e5614f97a8856b4a8415a52f589324bd2436d2c710da5e523f5c7e10fd55d5618390fead5f420c8d685fb2375504684191b30c0646b29a3c0e301694c5e88d90b90576382a97dc53927f546a630085ff23514a860209596904f0c0c1868960856b0fec19a930702fe5abc15a45e587921cf2036c06d00a601342f289c30c972a1c32545e58bca01b4325c06f00a6013403a852b0a2117962f2899f104e26fc036805300a2013498a871113764b9c32586bf136226ac08b88b70ca21a7c43297550db1179603685e4904f01b4029804f104e268c95085410b154a8641389a32542270c036858d133e1c342e693a9096660c2950c06d00a60134423c4b33065209e0368053009a209c4cd88470b92270c543c6cf09521462423c827133616fc0368053009a163428884a90a36146430286cf0d962154a9589c2904f01b4029804d0a2201b42c6851b0c92171c4cf85e58a721792324c5bf0e6e5f72036c58d0b8a211c4df8827134616fc324899b262e01b43678a87138501b62c68847137e209c4d18649133617140288021003e01b401192572542228494c930b133e179cbd889c3258e045a950c6ad0b7e4bec39e4737a4e21de498486e7268d19262df85c500a6013425489bb0d424a84289851b0c0a216c42b886524e21de439b86e728221922950c4a90b7e171433f86cf0d9613f44e18117258e22cc3bc93b5254226aa413c847137e17142c685db096617844cf89c30e1a60c44dd86a1255e1afc45b88b310ca192433f86cb09fa139408b84531356194441346499376014c028804d0a26146c36c864f25ce1924bf089aab06301bc029804d00ea266c2e18a870a56144aa95d52b022d2a1e35d8751150e26ea423c02500ea60c442389a30bb6611429d84550aa5211e4dd85c50b1a16544cf98451336147c2de884726d9) (ReplayFast.packedGroup 6 0x12c0238cdb194632862458d1d0a9d197e673804d0d221a046508ce319a20a1c6429563308e00dc0aa84eb01f233ac670849519ba333c07b8ca519ce121c02086170b2a166c923808b19b60a24025979d0cbd33ae2c6871e99c7185430d946c99af013402086910c2a1a0430c849502d211542a684ea9943013402086fd092603fc6508293011605a42a74ca189f6336c23e84df189200d430a861b19a2558c1279227199e0cfc66680ef190a055409587a730a502de18a80b719d502e664286150c32115425d8c49008232843d587950f9a02ec05c80ef001a333ca6c97f719a13286642804d0f96328cac881a298d3137c249986518d2312466780ef0c2a186422a84bb0e2e3214668815501761e4c3d4812b067e55ecaaf4c698c2a186ca7d933498a7115434886810212552a435c61b0c32013404f8ca0816f33dc02086910dfa1a4c37f86170c361864ab3849502ce374405b886b0212137c2ca871b248e087cb198c530116312c1ca81a9269e0f8401883c118d25ec2650c03118db1bf437f81e303ba048a634c04d0dfa1bfc10f8c4b03c6048a435c681308e1a44275810102ce1a2430b859510d502dec2381670d121a443408617016e13ac2ca810110d7491c28996050a1d02de38b849530ca137c08481670dfe185430b8595248e199cbf08273052a0d7c05b960730ae32dc6878d3b0dfe0d7c4358d5f1a0232842b28ad490d7053c64d8c5d1a4633f41a38111299621aa05bcc63188231bc6368c6902aa597c1a380ef284602da629c617009a01446398c7b18ee31ac31c985a989705ec10f431599ee185430c83151896336c24584550976314c26f84f719c6312467295f1039e328c68e957498a70314344869119ba14542bb8ce10bfa338a625ccf70c2a1864625849309be115425d8c5318b257c40d6810919ae32b40af821e99af58843c987a90f963252629c49309be0424062804118a6315e02986fd0dfe1bdc2a78d1d26c5314e029986702f705ecc284c4b818a1a24348851311131a2434886fd0a2a15dc2a7431599ee618466b831511121a4422b8689018a144a444c6fd0c2a1864249810908aa12ec44495f1035a6132444c4df008a317c23e8889189e03a41428c4b18a6057c0ed94fc98a7137c6228c43189b052cbf84c4b81d2124c26f8041188e312c62295c10f3a1ea49c14c4b988e025c14280e908fa042402280c5009e4be40af935f021e310c3c4815518a6486c1498c4d18960b3c11180cf298e1e863ed87a09113137c62f8493018a01046848c47012e51e462b805f019a1e743d49383188a013c4448c5302aa310a62bc4df18b604240209869059a3584626863905aa315c65d8c4728f2025c06286fd0dfe1bdc30b8c45290231740f688ed26c552062d085652901342622b86890d2234240f08518b0d3137c0628041188e51e404b80d30f3a1ea49c18c45009e4d7c0878125188551e608481c90386315c65d8c449a130424c33431588ae125c18a80e501d2342426f9865189d0c5630a8619092e115425d8457062a1e4c3ce96211a12042426f9865189e51e406881ad30cf1bf4c26c21f2ab7059c2a75479859a0b3cc268c4c9a130314a3c43158c2a186424b84550976115c06286890d220c540d695f11a12144a9c1c7cb18850c563d4861508ae031437e861b062a002c047809728f2137c623819b0a9e310c38b812929f6324a18ac0c508ae0c5430a8619092e115425d80cf0f361e4405a94791a13137c3d48615092e185c3339383052a314c625965f18850c5630a8619092e1154166984d2ab634241678d1905321a4434084eb02020c52c32c6150c2e4ba2c31c109241d556e084955b043d335e30a86170c32337424984df08aa312425d8035011e039405a87930f1e1e6406782cd19ae613466682cf25d2333a66bc7a9008a339c23e8c850f96328c66b8cd102aa0a1c3c34cd786de333416a836d19ad618634884570d12031428d8512b0bf0a043c458478dfa185430c984708a95f76353870524fd35ee6bd97dd1ad1137e30a86190926137aaf6c15f2bd94896027811924496176a4580b2b0b7280c2df8a30b02f1e44ac052258c36186401e981692170a2c17392248877024407780b2816f00dc15d80b3016e242c006843b0f050bae17595bcb0b30d2c093585783c6087ac2ac1ef270d614e024827b0f0561460be9262b0671c243838b1a9027204c93e57e1afc21c6a9e8c1710b9616fc9e857b999ca326c62e86eb19655e7666d8ccd0c72339ab1dc6a70e0a58ec9da5725852e56d2acecc3730662e9aabec1e9241d55a69fb979d299955761e983c916f14cd66248ccf0576332a6b7c0fb241d35b69fb8821114e481a6b0c28b2449356623c87889aab066ca0f4d2996520f1c5f04cbb82be32ea26fc4df08a934966ad86011ab1347630b86190af611ca68ac6ad0b861cf2679d335268931f63df817890d703bcace463d8e1e18f22a6c0f901150d4619183cd06a10d6e4358c7d0e261c541ad86890d26186c30c854d00ee01bc68e8cf31a2a0c5c07e840505fe0dbc101817d2f7134760378077010622240848d1d1a525572679cd61021634746b68cf29a2b0d6c6b78d1c8a9b0d6c4358c7d0eda1c4c1c8831f1a2a0e4c1c783830c2a185c30d86192eea153497b95d52ba655f4ab480311aaa194451b4d15a41e))))) (q (q (q (ReplayFast.packedGroup 6 0x11e491a8285050635cc3898d348cbf33dc26f8c430f5602dc09395670c0217d468c8caf1aca35a402385771a4a02e605c80b702f6054c01b87131ace197c6364c4382f602dc62186010f9632ba621c17b0f9632c249bccf702f602dc3d380a5308e12ec43587cb126e137c6209225195e18046584c41816e33043008cc2926f559c05b8c5b188e31142fa857918b9242e23e94c290d71e443d389368cbf049cab38cf70d121a4c30b861b04e6340c66b96eb04e1084609380b701ea03cc68c417baace05ec05b8c990aee17d464d417b816e326464a817b016e049cab38c8d0422327438b8421191d084667b956709be310c01a80b70096049c64680f3308e12ec24a8041050a11f44858c8f02d2197c4358c8b01fe318cb1082cf0f261e3c3c3879904225fe2485c127191a108405b486b88fa049c67b9567191a0a1426f8c43016e012c079984709760834020816910d6318c02692f50526322415d921903460534ac88c8090d733dcab3849502d2010490d8c8b0c72310c0938c8d308e12ec34486930c2e0314b1082cf05f21e4c4af87d70116531c149822319110c560db95f085cb559c1728c730aee31e2172c4fb09fe3572093c12719ee611c25d80b7062a0b9462d80ed1216356c4358c651985242e67b9567024e316c34098470d2213ac25d849509f615dc68e8c771ae232c40e795f090d702dc67b9567024e0b9462d80ed092a611cc328d73062a054c01b84bb08fa21ac63b96210f261e443d4948930a61f2c1438d0b19620dbc69a486b99ee559c24a812730ca0b946b98c5b062a02dc020804d12165644685956119610b9667b9567092a1a04c238691024e13acc3280b7041a01042fa82e5009a13ec485956319de21ac27f95911aee357423e97b890d733dcab384950d02611c348812709d66194172890b2ac633bc27d80b70bea0c540a984ff1aee331462e8d5d01da11f443542e598820b946294c6781da31960528c57a84657fa629c1272eba02da620c0b70bea0c5467b9567308e1a4409384bb092a1a2463c8c5d2c421e4c28c87a91a3a1f2c65942e5862a33dcab384950d02611c348812709d6619408580b7008215dc2bc82e5188231ec6398c6508fa1bac143827b18de578c63542e5862a33dcc23812709760b94af8958718890b9605b80e702a600dc67b9567092a611c09398650976185c30d81b7037a31140a08cb519565884172879130a6329a18ac68119ee559cc238691024e13ac25d80b71932310c2fa8c9b09fe318caf881b7036232042bc8c82824f33dc05b84df024e314a0bdc601192d049e093819d016e0c540bd860118ee330c05287a50f3218620bdc0b719ee137c18a817b02a6049c0ce861b0c2a5a0cab384951ac633e463a8cc10bea01146b2857730ca34946b3828108fa222218ac0b702a6049c0ce810319ee137cab3849500821bf437f804d013e242c931810f0246058c68e808b062a3494139829918d21e2423c847d1acd049e0818cf709be559c24a8041024e5fdc97886910d12014c2894127816e315c0a995670c361854b418127192604ac3d58c6918ce18042fd8cfb1a6a35c413f85771ab6012c642c4792469319e05b8cf709be319a636c47d246931a610c80b698cf34c420e8d4698af02dc67b84df18a7325c3008c989897185430d824b19e13126901958885d703f41754b93ac5e1e0a49bd84501692226089878890d7044cb0846f785364ad232fc6890d26185c30d828d04e2486c1b5810b272d18660d8968e88c703cc0768c4e862b012c0248d0684771fdc1c4417b81ea563a093c0370072322205cc4211a6102de67b80b70172559c07d8167024e087a0a0ccb508fa32b2093c04d00821a4c30d861903ba21ac636934f006102e605b831519ee050405c8041024e014c24588891896137c62b41418dfa556a093c0b918c6087c0d68127009e561c63241278172087c02086fd0dfe1bdc6258127033e4c9c9b141278d121a440d484df0a2502e630a86190106314a05bc0b7062a33dc37e8c670172125cc328713024e31a42a7412799ee02dc18a8c670c2a02e424b86170cce33446678c8502aa186430a849708aa013402086910d02186c1478295199a332caaf84eb013e00c4087812704761eb205cc65f1996050405c890b199a088c30b84fb2f3a339c66d847d01fe137c02680410d221bf437f854f2fee557c1af84ff19ca16cc0d1817b1726029c2e384628173124c26f865f19961bf499a80b90a9d05066738cdd090e32140a08c4901e224dc650815502ae3344bfb8ce09943197c665890b199a088c0248ce7050200e402087830f4e3284a4f8cb89943242c66680fd009a186c30c80a72b2200c4651810f29a524de66e8141189203c46428ce7090e197c6658281009a01046529335126e068cac88c4d19450506642814102aa055c668871519c1050602686190c36010404f8031021e321466e8ce70cbe332c14086fd19c603dc667890b199a088c0a082cd19aa33ac09387a50fa6531c6508cda99d75a04aaf4cd59996242c6668223021e027c07c8c850dfa1bfc6518123033a52fc66a87a530b1050602686190c36010404f803101f21bf437f80e1028205ec09141418d121a4430b81fd02825c3a671cce70cbe332c1408cdd090e338c02686190c36010404f8031021e1e246424ce38dfa) (ReplayFast.packedGroup 6 0x28ec31986350d7e193c34e86db061a24f248fc07b00f201dc03e801d03421d4435f8a3a8573010498f80412b2e0ae449a86a1123e4cac4c187390e7a1c1c2df897a93070f0cb1b9440926341648e0826f0e2e0df41bc840529a1247e03d807900ee01f400e81a1114247549638931130619dc48f498380f601e403b807d003a06844f7870d0eaa0f8c1f489f7136d0ae6020959700f601e403b807d003a068415c8983258e27ac33b8a2893070104acb82b92656068401f88b7116621943bc920713061b0c51a897f0c66193c9358988946b1abc9958705268a5f7c62f42b98d5e4cac03d807900ee01f400e81a12c8241643278a35116e22cc3bc9207131225fc35f870505724d1251ac9fd1ada262433b897893fb286433b89e88deb27f4306932b03420104acb8c4518ba1bd44e38973139a1c2451a89b113b128d629781a10e1a4cac4b98723116a4c0c191975b132d1bd662e8c450082565c9958077007e01f437a89e512f216f44f7852b0a3e42d411c891e8deb068438686a9188a01ec03c807700fa007437a8c650ea222dc4328a070a3e1b643278651146931960d086bf140d1bd60d0870d0c1a4cac03d807900ee01f400e87230a5e12842de93092722213c35f86c311721d541f1898914521c244fb86f5064626da4fed7e5034201e403b804100f601f4acb8c4518ba27a44fe89d1094216f49c886bf1431318e0238c4c98c317342e489e492df0f744b74c5fa40e1ce41e7896e946b41645004a0f894217049c849f7855e507c19a929304de59f45b049e18dda4aba0d0c041263e0684020959713ee01e403b807b00fa283c995899118be27849b6884f115628d497b97e527b6291251ac1a118be278450780412b2e27dc9b6884d26324cac4c88a3527ee250a62fc1a1007e47bc5118a0f18ba29142df932b132228d499e931298bb00f402086b718b712a42764c598c1a4c120d0d761034121ee7ce936c83435b842e28c4503422384020959711b601e403b821f10f623e43b5889690f706842df8c5910f6231262cc5bf0a5e228494c85a902d65cb2629c6a10e79192628f86488397072c0e18f50989f39640e38e209897401c1a59030988f0f840d549a18e02154a4cec1972e59068603c81ad034249dc20080190082565c0a385550aa61c54380837a83430104acb81ad00f201dc10f88970ed6311c4ce89bd136e173c10a86a1263e00f400c80170082065c4d081a10b7e1cf445088ab25321df49b686092d8a265a623c1ad0082565c00c8017188a065c1f3807900ee06b410f8019028e00f402096e1080e08546dc8ec5209e3d2445e814b0222142c27f90512bde414a622c041263d22f67e4942b1e91110614084830dd500ce45e86a100ee00cc020807b118a0c7c186952324d65bdcb2496b90502121c05a8793102a1e1c2208217204528d632790591469269e1ed933a8aef037cb30967c88c7269cbf289bc8817023c072985d2ff10076231808b008215dc00e95970b8a102cb808b3fa75214aa205c5c52dc227dc2e38a0e803b118c0458577188a102c00e469981be1b4c20282fb05ea1a641379266803b037c00e85c5167e09bc23992670a2212a42954c438c1a21dc3ef9354967f037c202801d0b8a5b84b3e82f5053a1a64157830124ce39a482c864f265659046218c47126e2cfc48f4c478b9a27a2205c0df080a00742e2840b08e609bc47f4c4588c64a840454c43932217244bd4c41a0b209bc38b837e946b29043288a34967f17344a14937a7ee0f2cbd348ff863e0bd2403c32d2de515de59f85768fb30f7c30c465f900e53322bbc46301161714b708577141e17444704619865a5e0a2bbc463011617242e296e10b9623fa231c5c52dc20134029846323a212cc26f8a11080a172caec454d80a2013c380838089bf014402686990d1a0bfa231c05300a2013402785c50da64744259966105fe1014adc84630bb2175c4f3446391be174c47242e5851e1244a59424d89165f4a108c3ef07ce2d120bdc6af273505061a38f0a824f017c09940b98fb204ca05bccf7016e049c05c846309be084205cc0b7024e559c10680b92aca1c546ba40b9816e33dcab380b9308e05ec0a981270976185430d85f505ca0504139854d18ce15dc30c87930f5204ac3e5833f0cbe09343888cef2ae60dbc65a457784e60a141408c4a8a9b559c0938c4f050a1532172c0b902f633dcab39847097602dc1728c6718ba15dc62c42e5816e33dc05c89370f661a04c23869109d605ec25d861705ca310408887cb036e1eac6b587950aae58849238c58988333dcab384951882357468e8cb2988315dc6568579197d050605b85f519ee559c05c8937308e05ec0a980370976012c22b878308fa153463386190f261ea43e5865f0e22331c6bb85790281197e6bc8cb70af2332230cc0b719ee559cc2384bb0d021a44275854d0bea049c30a861b2c424f8430c871129f6340230ccc7b09fe35da2a6cc610e22317a05cc0b702f6049c67b9567092a137c32f8d1d244a3494620804b014a1eac2a686011a3202e46b4454d99ee559c0bd80b709be197c9128c41014a1eac49b879b092a3474692804b02c6013c0a980370082358c23c8619246a31dc139854c8cbf33dc26f80b702f6054c01b81272ace310c3d5865f1ac6348465885fb008e35c46ba85771a4a)) (q (ReplayFast.packedGroup 6 0x6844138934803706f40e68f42802f59fc00d803d0342259c47c83eb002e01dc070807b063a006403c803f043e085475f90211c96484480281cf068e3d0c1b6901e80371b3c00c83d3119e5214456877f0066108c21383832cfe0854a4288a910ca1a840d0801b00f6232c9f7964711a6193c30c88e72eb209c2019c019119e5214456877f07a6068403b807b063a1b3c03c803f07c61da4afe94d5258a171410f80331d7e40141a3842a80670064a4288ab0efa228494c88a910ca1f941e987070342085446588db11c21b04297930b0b7e21f42d4867b013a128c01948cf80320f4c38381a112c2240cb2688cf136e0fac18d88f09207068403b807b063a006403c803f2cfe23c410f82151d7e0d1c80248cf884633cc40693b718d1006603e89912cfe01f44c88019119e068403b8989128e0c1c03d831d00f2087c10a92110b96173c4bd91cd12f100660d08947119e0fac00b807701c22624183807b063a01f44c88079003239bcafe81471eea06dc10f902091cf01e400c83fd2a820cd42c0837a8c330ff498e44bfa99a08e48e4923a807b068403b807b063a06844738827097e186401e803f057f43cc6f182bf2135239e49a8619007e068448184bf060e43cc779909b06965fb448444bf8ed612fa462c1a1104e0c1c48147d98576429230cc3dd097e1dac30c84090c8b1d9433f92e28c3301e403b821f0032005c622899c89d31c249ef4141828244cc1a58f00897f01f4bf28a23128613a425f82390fb22642274c07d12865f9451181a112d60f7c1ee899105be270225fc07d034225ac4a18303263600fc84683d10c32264218cc61f211501f64a6807d054e263418383ed0d8e19149958319146a242434f95a9078a200c96d947b084e219445d974b08c717ec9dd4319929a01f41538397131a0c1c18c97e50d8e1a941e395a72a361f7c440849f2d725d2c25e851b08c6254c4e84463807a010435b84e880fb4cac231894d131a0c1c1f681a100ee01ec18e83190d8e191451a8909122201f41ee869f007e0104872908d1dca439c1fd83470c3e231410a901880fb01dc01f807d078647c448c852b0a3e3bac1a5909288c725344c683070632068403b807b063a118c1e183d123e225cc03b803d007e01f4295851f1bb60afc8494463931a1a944a6829f060e068403b807b063a0c643638723007a00fc020896f211a37548738d1308c608e430f96ab093e12fc4b986b709d9118e18c81a100ee01ec18e894d131a0c1c4b78ee5007e42341f690e52fca1b1c322846312fe0d1c4de83fb0ba2239a4b7c3190c8a25bc4cb83dd08c525be4b78318932f26344a6830707da068403b807b063a00fcb3c82390fbe1f948ea880f212a60249dd498d834201dc03d831d06325f944a686c70e4600f401f8041143226344db89a7131224d41e8829f0d564cbc11c88272fb63724848908d18861d0425f849f09da27624c6c3192fca28644a6932b13120b7c49a493d8d3e0fb436392bd24ba49f218cc319034201dc01f807b127a0c744cb909a927b191451d830712990c663228a3b129a0c1c322932b131a24f44cb8645147625343638723034201dc01e804100f60a7c3528239063228748848de31a4e27344f9888313ba12fc3a749cd807e0104ba486330d3a5a9a4e3c4c72205265e3a5876c92af0c8ca3a4953929a0a7c3638973132e4d541f987530fbd25364a686190c8a06844b383df129b06844b081a1128e19144b397e512ae253411c8902929b068403b807b063a06843228967120606846228953007e0c3462e90950b7a25320a0c343028124a628d974a8c930f341f98c6e8c8b191402085550b1a27bcacb85530a76318449486770c922792494c8b90efa539a322c9ef0d42010432295970aa6271c380853b1362273445995390b7e1de4383873d12e60f0cbc14645808219142e293a92b2e3182322c041007a139c28d803f23de27bc35085532b2e14ec49497cd0c9e1912494c9ef110622043bc91d50cee27f46fb89e48c8b01042a9853b2b2e01dc4f781a100f600f427384a909da0c6433f803f23de01e400c89e912521c1432c86510cb627ac32284f709f6373c85d90971dba42cc73280ef008a57cc62681ad028e3d8a494c077034201ec18c803f13f6255c49485bf060a42524f4c07713de068403d8319007a27a450089fb12ae24a42df83051bb928064f7803d00821c14328861f13d6380c27b864493d327bc398874b13d21c14328861f13d6191427b8a0e93d727aca9c8a00941f01043b6919493d327bc35f89e913f624a438682bf2395281e3868c6a93df06844b086c714520104acb89ef141e31145034c738e1a1734a9d4c6f854e60d2514c935034200fc637896113b247bc50c8705256226dc338832f0786603418183ed145122be1e788ae98df068401f896113b2262414f91ef07a6481c1819693143131ae2e6875098d328644f989d898cb47248ea85d107ea503a62fc8b710ca5f3251ac93d2fca24a2514c38319e527ce01f80410d6a18d24ded2f3252d260e35f86da923f1724c1197bc8deb193c15cc6bf24d506860d080410dea565c15c89f30e1a247c4c1893d2656263403d807900ee01f400e81a10e9600fcc1c8239137a507c1fc817f031623e42f783ef215d260e15c81a10082565c4f9870d123e22dc432803f143a) (q (ReplayFast.packedGroup 6 0x394bfc496183ba55224adc67b2f5d0fc61f89446929f1c849ea426b855a09aa480c6bd257923a61e2969c91830c8cbea47358e1255da348c6a52a4502b634880ac8d8b00ecae64693802e127414c92fe807b1314b328793016a0014007803c8d1303d46424545839e052c088856508ba55fa0e9d6d507920f5452641c18382417484381d31cb907060e0918d037a3a920e0c1c1037e3a62272c77923fa0c8ca77866d073d12b638697b487ef1a4c1e043bb87020de408e96a8871b005c1c783d907760e34a7b94f10a8a051a1a4c6b7243905ee21c95948193013402985110b8a263406489910bde12cc28996670d1e1aec34486cb11820d244b289f1034e0fdc36288b323fa1de40bd8a3f113a5a1c4dd898b299a24e20bdc17b268a286c2568d1513b505ee386817b09ca1c1c4b0898a89cb1cc44c4934926ea276a0bdc5c30e6a276ca74893902f626ea1a4c053009a14444c885ef096626344a784e5087213ac06485130d7623041a488e90b8a4b1c45b931911661de448084ad238e06748f8894114421a94a79494f809a014c4c680c90a2226442f784b32cce144c35d88c1069223a42e292c7116e4c644598779120247f443295f902d614ec0c5894f00da153a4a7c3f512b6277c351894e92b70eccb4383c3074228ac1918948929f25a44ef851f2e95240638586a126922404afc818b2f0e266a480c6a10e16139421c94f3095a471c0c5892d02f626aa474c0c906922644029804d0a2217bc46084b30a261b2c35d89ed0e1a26c4459877911d228c49a489d7238e062c499817b022d23a60648053009a14444c885ef0966144c36589ed136222dc432966712be601c47489d6869303244c88053009a14442f788c10966144c365868f2cce26342e286e30dd20d244af92af11721df44808a3107660f0ca3a889d022d2406382895b142e12b44eb434980a6013428885c5019226442f788c10966144c3479667131a240437192af11721df437483490e0e256c4a789770a7657e4b4a816b27e6266a4adc51f0b8625ea1a4c6e3255e22cc8fe834912d22274b43894b12925e9448243498dc64abc45b87e50dd2256c1d9889d2d0e0f0ca3a891512e2227c1a488ca92b71ba437195f902d6062c9f989be92031b8c029804d0a22171406492af116e21943f289910bde230425985130d76599c4c684eb016223a4480896912821a9414f8305058a1b6c118864f0ca218c451049018e0a57e42e2816b03164dd437486e312b64fcc4d548e980a6013428889910bde12cc4c684eb2cce47c48f2819d081a15342dc48c191be014c02684b30a2623d436588ed136222dc98c88b32cce2334432980711ae26342728439118223f48fe91e52d0e0fb446488d5299a2342460c6a1095a23a432887050c4121fe7de8ea3036e420a346cfbd03863a8a22cc1af1f790b4e0b893f125a10b461ee963e825f14e42ca854e819326444ce804d00a603244f186d312da240428885ef025e291c25691c729d22514512816b13860fc443f412f80a6013428885ef0192278c4ce868d12e657e2064c99d0d9628dc52186d312da2304480804d00a6263428f82d1239a27e406485c3148e0b4c3a140c980a60144021804d009e3ed486791971d3e04bc098825704aa116422d80c924850b464ce8a430d46147c3658a370da625b435d804d00a6014450887250b7a128486791971d3e18e416896ff0db1267602680530a22144c25989978bde2646029804f0b2a496a4c6c67f0d0a144a4b9c6b712e5262651f93b5143525fe0de81cd1e9925ee026804f1f6a3a7c0db8608895b12b49ba49798d665a1a4b9d1f1033a063a4b7c07100de087a4b5c8e50b7e23f24b3c5fd20e5258619688988a1b0a8c1e798250e71141e28685070d35254e0b0857d06d1253600b9233254d251e196953c9287005cafd493588fa16b248cc035172511763cf881b019a003c22e4911885e11dc221490988fe00ec07a81590f05240e01a80e50ee923e61c8837891e35e642f748e786fe4f9c1bd48e1802e46fc8ef48db8ba208548e793ba91a712648db48cf806e00d46c744cb871e0cd4b9996848983029c8e942d38d1a14ec2d984fd2b461b4c16985c3119d0b4e346853b0b6613f428695a30da65aec3b6868d2bf2062c33f873107660c5c206819d033639cc87b8ddb204a132c0de8abb0d1a57e40c5816b0d121aec36e8883110247f41698be1157a0fc4969832111310b4e35d867f07660c5c206819d1a2e346c73990f71bb60b4c2608876919f005c4b68b6914da5da41088317081a5aec87b48cb8d4a5ca21a8c3cb05460c8c11c87090d5622a445388a126321f943f991c90ffe0b0cb9b835106a60e94241828302aa2222462c70907960a8c49b9331082a55a2413c2a3078e5c0a338c67120ba105481f4671884244ea30cc481087d16b601c9424826b054409a43db8562037405741a187b619c204ec80525b6213c45685ad00fb19ac39e407b875a04641c04079a53247248f54077802e022c97882990e35010616a94db001a034a01fc017009e4c4201ec03b098a11fc9c74017a656005a019cb73290900668c9861f217d005e00b807d148200f452281a112d60064a4288a910ca591c327803f008200cc3198a22806701f40d0896b007a2914a4288a90fca59e44a140178066231400b4033802e) (ReplayFast.packedGroup 6 0x16f43608725060e5d2c44080db053e0c5c68f887681b704f458540d78a0a17142e482cd027a171c2e58aa301b611a4365971901ae143c045831d07262c2c2e385c90b962a8c238829f0276306418386c10b3a150c601859f171e0cb4916858b06fa0f8c118825305b21fac348459f98321a942cf864706fe193c1fd982b1785167e32092e68a87171c2e485cb154611c4352829f02760c1c36087250c3a150c32392270b162e3c62182390b3e42522c5c32d06bd150e3278641265e0df41968b8e8a1f099c25ac6630c8d11c61e883c7171e59145e1435b884e4c8c44a40dbae761b2c32682530c9e04f460c80db0952035c28c850f018a146c238835b054e1cbc5e1435b8a36193c1ad829d08e1036e16680db2e761b2c326828f28625c6425a86952c1a280225ac50f0936537a06dc6cb01b650c4b8c89fc88e30c1c36082db24b21b7a1adc51b06b61a6c28b86b70d6a306c6078c1916161c143609648827b1b2cb8c927b08e24fe4136828f0b06150c25a93ab0a32126c07f813d0115160e9fc927b051e09b423886cb2e322f842c197b70286058c50080170a3114162e585c90b8e171448386cb2e3214145a98a6d24f611c40a2826d01b6150c2c545058d965c6482c91c104de4a4c2368aa3080a1a6406f850511c21452483cb63182a28dc1048ab6917f0124b82898890d31c2411c89d71382230420c97810fe109664bd87a104b10fc615386a10d820c1c39e88a9114222b491c886523921dfc16e82d92e965d5cb7c83f1084e108c075827b27a50b5e06094ba83f7031421182d70706094c1be81fb06f1219e10a8426906f0c14b6548318d4250e44d8482f8cd6169a3fac6c3266d19f601a8039061a0b02286c3c907d2494c45991fd0ef21cec25cc6e923b112de25b84b8899f5efcb3342c5807200dc4838927121e1c2419188670da9068645f81a113fe133c5178b93022e00e41628a33125e289c15183c70d221afc8fc42c5899e28bc16284d58ed61d1a162c8bf034227fc2678a2f1726045c01c803707860f7c4c0892f06460a8c26a8a330a1a0d3c3fa87e5058914362678a2f07061dac38d8a2726e2225c3278a132f2a257226ac2a3064600d401c80370ffa0fa440188010fca1fcc16483530dc659ba0d0c1a1099e28bc26a91f10b7a275226ac4cf145e13541ef898089ab06842678a2f09aa1b8c3848a1326e2289c3b58a330b7a172435f89d50ea24b9c45b892f0c9e219415c44d58786133c5178039006e13541a98323309513561e184cf145e00e43fa87e507ba24bc08b82a3058b1a4451341a1899e28bc01c803b006e068408b82c513020c8c26a89d50a1a284c38491f1125e0f0c43387fe8a1b13544ea8453007600dc78b44d5858a26042678a2f006a00ec250850d09aa20c44178821253219f436a8a130d664b8c3b597bd14651b5601c803b0e12189a33ec0350076128428684d510621fcc41081a1022e0b144c08323099e28bc01c80370dce189c1a98a13078658fa286c6b1125d0b162678a2f07be0b14b1f8a12858b133c51796ed13aa12840d08117006a00e401d86a909aa20c441b883510421f9c4978a270c4a0a8c33e86d5058906862678a2f07ba24bc0d08981099e28bc01a803b076647c4b1f869d13aa284c25084d510d21ffa0d0c92f099e28bc1ee8035007600dcb7689d509421ac426a88370fce0eccb1f867f0d0e289c0d08d9918ee489c82a966d05f22572267ca270a1a31bc267450d8a1a170c4ea44cf8a1a2754350803500761cf445488330a3e133a286c6a1095231d408b8c6b13fe24bc01a8039079e0a8c16487df0fca4724454850d02d657e263acc79115231d49d1892e98eb12a435080b70e0a284c35a89cd125e257463a94f918ed31e625480b710ca31e43828a130d6a31d44e6895c98f31f9498c84a90d4200ec05b80390c4e284c35a89cd12ba24bc63bc03500725eca63ac6c10d424b9c32797a3125d31be1ea892e98d731ac1e7892e98d7289c3508035007224bc15182c90fca22a42df873c8007002c00180eb2c2531a61e983c916d5318635992e30e264e22093c1c3022a1e643d881271a5d005e00b92f48973005c25c4c5d802e59d2626c0172c31311600b926e97c3005ca194209802e08225d8c01730052e4e00b976896e7005cbf54b69802e551a1dfc017077d291600b96f08a8f005c2a3418d802e0632520c0172c6128ee00b96a0946b005c97c4a2b802e595a0c9c017032528a600b95569447005c8ef4a1d802e4eca50dc0172761150e00b85429433005c9604a17802e4d6a2cbc0170b2d283e00b91c49403005c94044ab802e12aa4fec017250927ee00b921a93ef005c90b4031802e00c2045c0170115271e4fb89c7222a131488249c78992271a4fbcddd1bb6130c6ec49f3968e0c0c57949ef9bf20aec85649eb8e0e4c942d449e9a496609a4f2c01709324b724eed2fd039a06f47aa49d98d5a497a344c04b0d111436357850c90d703b443549d7878e5f8a1d3c70d074d27461f28bb0929f1c144a749018d3e2402474c6ab11d124d60258934939b1cbc95f4937854624da4e0c3cb268126de07d957c81af12a406b45058da6141239ac3cb0e6926ae0a594ce934f11dcb0443db896a0f6a4cec3f913ed262613a961e92f7039cb2e45bb8a6a610a201c4030b75211e2f0884692e7)))) (q (q (ReplayFast.packedGroup 6 0x1cec53388a081b701e458e83c907d2143458180db116647f43bc84b9181d036e03c8b1d01b649f45868877162d1a3e53683dd15d201e458e83c310922c348fa868e909301e458e8a6d07ba2ba41f483df15b221248e68b0294db2da43948079163a0ecc34086850d0e47dc58c8ae90d320fa428f8a5511b6249c2e885bd16064eec5868947116657e4ab78ad88d1f1a6452a40798d1e1dac03c8ae9180629b42658ad895930f64159946e94db2c6c1e98a6d1592304c52a83eb042a2c6cc198be0982701e4574817f0bda01e4b858ae8980701e46014a6d80f22ba45369773161929b603c8ae92eb601e4574941f02d60cd46378c130b8a1cac58d937d15b260cc53688a1253216a42968ab698df16fc2de8b1b23ca2bda609c079254a2ba22f2d499284101e603c85e50bc22c322f2c68f0ed62c6c1e493dd00f216fc2f288a10bda304a5f0cc0f101a2f82635c5bf0a762c32607d1fd0ef22c7c39d468f9632225c5648307062e1a3c1fe840915d229546078b1b07924f7487997512eae0f843278c43871e1c6a607c3fd15d2102452a80790b8a17845868171042a3f849088c0783361d1a347c8971592303c3b2868f112e2b241f583e514aa4a245744c0387fa2ba234ccc031d1a1a645864c03a4162c0a495c1812bf114364938a55125622cc3bc850d0e7924ae4938a550b9a1c3449692c7302a2c5c2a18ac88a1b1c34334866b0d5a14349c88af715d253b458649278b9a1c341f78755116647f43bc892b1636249c58fc5c30b7e2bdc58691c729d205ac9ff8ae8924f24ac58d870d0b9a0fbc3aa88b30ef2249c57485e50cd21432495c3ef1256249c574884907be2b62495c3ef124e2ba4424940d15b1249e38685cd07de1d5445d877f11721f1c45b8865042a249c5648b1f078624ac58d8b1907661a7435b974b0a3e2bda5b4d1f115ed2c7e2e683ef0e1a1d5445c87c711761dfc10a892715921d7458c492b87a62da2493c3352c6e0fe4a0f83c302d610949f481d490931c342e68755116647f434c9421161a05acb97469987d21c342e6875511661de48fe9271116a20fc3f988b710ca249c495852f26da2bdc34c85bf163647c4b7683c315b22124ad4832328422954564966f073e0a7433a82a916322c7c10b82190c0217fc36e86d90ace0c3c210847d11121e0ca4b834e963f1c342e6875511761dfc2138301080a1b4c58f4699a6da2bdc43e867b0cd6179458d96ed15b2100e19183c5073d036e00683ef07d2295415a8ae880f349e43b58b1b00f20f241e98b6915d101e658c80db15d201e458192a5159249e43b58b1b27ba16542018b0d0b7e1cf4b8486988807100c9d48a5515ee0fac10a8c0281b72c6493c876b1636036cb708ac891471824451873c81b7249c49583e501b60fc46038b0c80f301e45868b19254a100c564831714aa0c1c1f585cf1a4643bc87d83a9113101e693c876b16364f742df873d11421b3c03c954115d101e658c92790ed62c6c2df89271256036c03c8ac92e8a2952609c07914a9303e1668b19062e5d52603c5c327522bda601c6a30a3e49325f0c46716312da656c8b4f871e4f0a55bc0b70e05299e8ea892d14ce295415a83fb160654e458685e316d129b6b1b941f07861cec2df818b1619299e2e893ed258e2b244ce8b1694671dac3a248c586462312517c65127ed289e593851f15fd284e351851f0dc127fe35f82a3061a0fa41e395a705b251dc44096de8027004c12e49d7810e4f124eac29505360d7a4c0c6a32a112576356951726d924be2408442921f1b0c286490786463162475c5cd0b92301a2a1c26f0a852386be3854e91bb0fa492991ff28412366088958a913700d40779234912b03c4aff44e5879a139243bc5410bb6160a3f5c76b2b491bb6afe94d5028d081e18683031695032e30a870281731c3438580b9056a032cbba8c1283f70b4c2e4939c81971c2c38680b9056a0fec37680cb066a1b8c58293a311522284456923923aa1dfc3f5941f169e1b1c9458303252e08340fd82068fd705fc05c46ed87aa2c1234cc8ad0efe22a443283072c8e5cd421140cb8e1a1c2c05c82b507da48fc5a740b98e1a1c2c0978a9c801b17241698755252e213ca09400b84ee52c43ce80cb0016003405c459f83da4b7a2a1c6cb0c9a11b406f840505fe0ac41568a45006204fcb7e42d38b9222e43aa85c911720b4c94b44718cc21c6a169c70d0dde172445c93bb08e211a43a581a7100a19d4363854305a616f44ce929308d6305c5f4839f078647c2169c6ed0b9219cc2d38543117211a49dd874b034e1b1c386899d05a611aa2a1c5c9117211a49dd874b034e1b1c33a870d0dde185c4028b51027a17a4534889b25f611aa238c8b9115617242df940885a71724c1183c505a611c2287cb7515da4fdc5e845058de60e82238c47116a204f42f48a6888e309bc9498a9f171a1014b42446b96824a4c5df44698d8660b216cc2a30d7e0c348fc96b882771ba4c1340d781ae04ec2e286c92eca172c2e3813d05b24d2c55042d98b96171c2e296e10d925d9409e8a632a822a0446c88dd01b62a7a09dc5c501ae172c3679541022e59fc47596e114ce068455980db26962ad206dc3e50b7e0f241f840d781ae171c2e48c150b962adc2e2846a81af14142e485c70b8a035c166813d18322fb4351851f0942) (q (ReplayFast.packedGroup 6 0x104476886d71d96335c1ef8ce18eda337605b951099b70ccc2a980b709ba596c50c4cd786ba1c046614cc9816e1db438f859b025e1cacaf24cc3835655b42a94411882233241ef8cc3207a456c20c91390eda1d7c8a98cd58bea455a661c411067e0a0c66a814f0842330c7674cd599920f7c208830130621054210905b1ea633a4844876d0e3e166c2ca8cd182365382666c1050a5533262088cc9207a332e20f9132999310448254c9f80a606ac0d287010142154c2188a2a88230cfc2088f0127d6067c0cd8df11fca454c0778113012204a43d587952bfe574425d84c7227e452c0848c8488230cfc1418411065a0d741ef819f03360c341888c9f198f0444a658c62993f327c6cd8eb71e4a3cb46628f290ebe1db2662c11528f9327e20a8f128823104419f832d06be0d741128289033e066c1258c9f02aa04ac20a87ab061a1e5466383771989331e6ff843b1fe1327e05b8051193e3abc6cd8f25128e303c0d681e318ba386c228983f0aaa12647904cc59b5210ec79d4cc389f21f2a208c411025a3276196837c882310447578c9f193a0cb4661837886ab0d5409444118602329c19f8411198a055427c812a998b34dc69c91391f22330e0f28947181d104619f8415061a10441889133033e066c6f88fe52b02044c660c7930f5204a265fcecf18c63d4a004c153014a22243d58009103a10fa399cc970f251b9e39986e69973223ca1687ca996f00ec9c74cb58e521cac3b64cb389865682658c72b0e5a17ba3d1d68f0f46269a657c41b1d8532b602480451c9132ae8a8875f22a9329e6538cab050a09dc8644cab994e430413d90e0994f09e4143828321893296865827721c5328e13d8287202d328680d82792079326e1a2834b213924260228da71f463ea47d2808f050e580c3c88908993304aca508910992f0a1cb954c95a1be452436b9156989f3cd47e481b71c7d301e60381c9036607147104c07917a06c40d78e2a80170b3c00541cb8fb2072c0d781b51c651f663ec81cb189d1f6671c8f2f039e3f3a2a2c4790a891d8e907821f02ce1c72340d28f016513160aa8788857f301c15f8e0d0986381215fc4c5098e464a057c76b0e521f6415f816525c64dc43a3867f0d021a14343819f0eca1d8c4db821f015e5fb4040806f06ca0944381836b045e27f2603d18f1c1613248d647638ec607b43b242bf8fb20afc3b5871d02ce4b8c9b8867f0d6e09343b1876503da087c08480fb13191f663b58c06857f1dac322876b0e3a059c97193710e8e19fc35b876303da167c10f819f07be02040848251057e463c70590b91e464c5c8a691ad068e132456942bf8ed64dc4971871d02ce19fc3b181ed043e02043a383df04a203ec07187290d0253940cf859f0d6e0afc64b87d91936325415d8ee113de3d9a64ac76b0fb2326c779910902aa32523ecc7d921c5325e64c8c9721c642947c9827d13dd325e64b8c9b84fe0a0c84d4c999e4e387475c8eb1098e070c5274c9782aa27bc7d88c9588fe00f24f7cc630f9611fc3d591931d361e54b1142bf9b5636746f18df31c0a0a0c23f8c62857b0afc15e89ee9927529c88d4c8b889200c2644c44d0c653216249852a99070f3c15186af2e720e7a640c171253247249e591da98f71a8c4328833099a5f6436c4c798c2e543a4a1c1650212250a457c2a3115d005e026801698ef124c8db40e1844e0922013c027027e038263ad6150f46117a637c0a701560bea008c155068e0042635cc6b08fa121c87a90f709ee43e42fa90fa98d71bac77348b18c5622c4ae44c418c56489a609c1112b95303e08d95348ddb1584088960a80f758dca0f8335080e0de41c0807b02c21bb2601c7212f2512b619183c50e0e12b21adc3e5078a0d6a5f0c6cd2d7d2e269768425029a056c2b541cb8362072a5b4ce3b1f8a06dc7984b1fa3fe60ba58ec6d32ff52c6eb7a8132963305540ac8ea6961b2c3458bc5c90b9a2c02586cb150b8e2c2a581c0fd01152bde57b8d9701de3baa57bc0f101ee364a574c59b2bc92b6656c8d9701ea363a56cc0f101da3b2a564c62b2a412a6e027805106fd29b642a860694cf1b2c1c64a55a3fe4eea4d9c051051e022a496d1c32775249e0fa8514909308a412744bf86460f2c25f45198d0a19fc02680530a311cce2e485cd17111b9e5cc85c7171d1a667f08ffb0dae400a27ac4f50ba2173c2e58c0889eb13d455585c7154513d62e685c915350e3633097ee865f3ce40db8e4285df0bbc27a869a82f719ac37387330b4d036e0bd8b0d0a76036c574818b2db105ee06d8ae9071a0f8c03c8b1d18de0b4c4278835065e2c6c1ee83b323e21a7457b8b192f7a12849b6851f0a5a2c0c0bd84cc865f01e458e838d07c60b4c42785c901b62ba4637926502d61a6456c832f15924e0234cc0db15d231bc1c683e300f22c7400688b30e0e0f4c60740db81b6295403c86991639036e03c8b1d124e2c0c06d8ad9078a47d48e68b0c81b701e458e8927160614e406d89b316351d361968ab681b701e458e838d07c62c6434788b30ef247f458f80da8d1f17449dd450d86fe3104147866689735a149139328871b1a3c58d8079163a0e3457480db07920fa42e185bf15ee2c349d49503238d0e363478b1b071a170c63585bf15ee1d34586438d8d1e2c6c03c8b1d125a0e3456c83d33066) (ReplayFast.packedGroup 6 0x166c4ea849d1366022c027837c81ab0d5c458870106ba166c00089d506be152c24e8301033a05f45b9806f01aa33b64fe8227048a089417c86cd00b92dce18089b30116013401182f529f607e43148b7318b7316c29548b186ae000417b93eb19da154c0cf8d090ec60204084832d0d070d7c68188b10d061a542754d0986ae0004676855302ce08741968d089a174d14382945e9a1312744d9835f13aa340c315833b0d1613ba103c207060e2b0a683c17d034533b6000835705ee33b41968d03893a2754b3b80cb0ccd34060378a2a99ff33c482a4cf98d9a5c622c5c41f083640fa1abc71d05ef000438980010e224fac1ef80010c9e162c1ab82f719c618ac2aa42f7a7d6162c1ab8cf90e56000455b94f507be0f0c9e182f699fb2604312ccff26d902a63148245015200c2179c6d10e5601441129227006218a415882f3080e0bea17bc6d10a7214f437e852d052a08c4395864f0602155421c84970c5622c4913824b09de089c17b94d72ec20f8c34e830d01b648243128aef16262c2452d88610b9e320267dd3670d421cf44548833061a0c1c5618ac70a3e5942054c2b101520be267cd84f27d533de0748e5499e30ccc38080bf1431338e9b392091209338638a854e8917014c245808a99bf14846314cd7825e57b2668c9472bd9327e3958cd0990b0a4c1b04001871e0002636d4d50bda26dc5434905861a036a44dc1b12bd120560278169093204141ca808a887b3714077843c826f044409b4681a36a17fc843443da0223d4c6e2827d057610f46314435886a154a03cc30d00f11046047868087170c341838904811b04240b2808d093214acab692e70aa61c041b0946f0526008cb07408d8a9e1554380849306c20a4c031d5d32c5100161c5803e8003000420886d7067e02dc00291471a663bec38f806327d6067c0cd8deb1fc603bc089809102521eac3ca80b32ba20aec89e8ce1213d018e20886d70002001477d8037229a451c142833f206e4da40a9812b0f56018c8a1808d07be1db421fc301083217d489b875f1929023664f835c80c7012c636400580020cfc002810900c63c0c8aa88e1033e066c6f98fe701de044c04881290f561e5405a95d1097632148a04063800a0424000871f02ce56c425d96ed011a067c0cd821f0eda06b42f695ab197607a421f881500c657c41868e3d1d06389c6628e80902b03a40778d8280c7067c6d78da51b0637bc04b8062887f3acc6ca8eab297a385a046c8e1000b00042088285067e335c002903f1e064554079815302561eac3ca85ff229e1264186808d1be64f8405984bb011e14ac07f8e86811b55b4082819d228214ac7f3848309760022002ccd707be02dc0008411050a4f0c38f876d09321cac05d81a3000a047c9568815011a0cb421f408d861a0cfc0a9841902561eac3ca889b01660234b3f8196913737b46f285f50ebe37ba40acefd1d82106477b875f0bea3bfa21fc0b70eda1cac08f84f119ce10ee81a8ceb1e8902ee39580b72ada154c3808ce506bd001607980ef1b6d0006002843f02aa0cfc09587ab0f9a1e543d2879908221b5c180889b0e3e059c18683070622105420d8cdf19c60f7c0cd80010d3256047054001816e0cfc65a876d025e205405d843b01663fdc00084c91faa33847fa48159bf6381c6d8875f2bb620547044ce3835245746fa81df0166087c047943499bf067c0cc810122ba3fac10f81e9035a34bc745489b800a10fc0aa833f02561eac3ca87a50f320424470819f11361c7c24c81670a56087c25d81ad061a0c1c18884150176034470081e91b19226e00288e10336067c1ef8109087e055419f812b0f561e543d287990e3e1db40b395b1043e12ec8e381ad0bda5d14a6a81e9061a0c1c18880d1159a2b1c05d85bf1b11001621f8155067e04ac3d587cd0f2a108420886d7016e00148388cdf0e3e226c0d58dbf01de0c3405980bb00021324806906119c3152cbc4489b8dae41c490a8c8707be06743b68fcb025e0c34183841520a61d7c83995db102b16845638b012e8a173c5294005887e055419f812b0f4a208c210841119ae0f7c67181a306220cfc0aa812b0f561c7c3ca8ce10e0214fc2a580051b8e420c83384c91029001619f815502561eac38f8795050a339c1868cef016602ec002808f0976226cad8848301fe394a677cd9f1b7633ae2418c6299c3055419f812b0f561e542a98ce11b8e0c3405980bb011e12ec72e80ff1909090632c824099c7335c1ef80b72ada04142aa855309321be4380853d0a7214ac1af92e719ca489c3b6901d2c4a419cadf906c990f106c8214815861a02ea3c8c791295110fe1888c87016e104436b8ce307be067c0cd8ceb1e3e3c8c6cb8eb50eda024438f8599025e5444380853d0a960d7c78a8483099257443c98815087e111c217861d1e36489cb124ceb8e36321c0848ce307be1db438f859b2cfe087a671cc8708221b5c470841b1e0d23861ae87010a9e059c4708553021255b410f852b0352077c8f894d52b19321e188842108223b4436b8ecb19ae0f7c3b6871f0b32321c76680b7050a338c380853f0a960d7c763848319ca363c0d184c919ce3a9c023814f19d30c3490c4ce7825e1db438f859b199207cca70974503e252e4bbd84b899cb041429592e7017e1b3cb0e822713fa01cc1254ce38842))) (q (ReplayFast.packedGroup 6 0x27bc6788a16817b32140148001017a06ac0d1812118861d8c25b96b306b33bcc19f911b205e3e0c07a8359135512de053804d07b204642bc81ef096d1d8eada84ff0ec5310e02681ab07be068c01480010e2a1db4097859b0b32578400b808b01c603f46718c43204a40b47a192291a75310e0008029034604bc2cc95e10b36005c026808b01fa310c635c75f1a1d310eb7d8d1d1a3631ac30090da824304840148c429a0f15e43b1d02f0dd7449c36fc5f52251048605e81ab07be068c6428029016e000419f87150eda1cac08f86eb024234e43b18d071a4a1b7a3b1c5990b3604340458051194e340419f875f0ec6347c6a3d025205a3d0c69dc48718c534e601480bd034606ac1ef8c850e2a02dc3b6872b023e1bac18b8d092dc134de02280371b3e3d4c7a78f452c4605543994d3592fe414a699ce7f082e3a4a698c15302561e943d8879901a234c430095891c6134c6ac48e2e998f588c2438047029e0a1c9864a879df6105c7874121805202f40d181ab07be321438a859b016e1db4395811f0dd616641ec8001067e56d49568ce7198e1d7c54380e31a4a392c6da902b02423d0a692cd251a333464693c1b7037639da692c15302561e943d895891a31348e2fa8e752bd23772690c7a50f32377caf48e769a333df42fa8f7e950f56c46268a86998f34640718d1f1e8648a4663901e9a3f08540a9812b0f4a1ec4ac48d1a98d70a1c20b8c6b1bad3476870841721f9346e7b884171ee93466ae994d5032d339e3b68eed1d7e3b8c673875f0bea3bba673c4171dcd1bae1968ce686b31eac0a9911b2256378c7c18487008e1bac2d6828721360d648714d17814e01341ec80b7023e12de0cb853b096e16ca36fce4b205236d4812902b0dbe3d0a683ceed1dd6364c75f8e151dde131ca3f4cc38222121cc2f4935806e393472a8e211cb6055402389ab050e121c9e046df839e60fa198c159029a3aaa05ecc850052000442f80bd06621b7c0b4801705e51b7e014833120aa4b9c64c8001190a02f442f835f0496089c17980b72ada518c2a986f92b650cc60008029190a02f442f833f066205a436f835905e60414626902f1de644ac73d909b2222054c07389348dbf32141988169000200a405e885f05e6330c08284990e021b7c0454331800200a464280bd10be0cc40ce82f30013321401480012ada041424c85530a561c0425d92e706be489c8178ef3225644247f08e7b194e120c0738008817b217c68383df0e2a1db42cc80bb017a33fe67f8d0f9a1e448c2fd91149a1f18042fa9116817b02dc09780bd1a131d7ca78496baba6030c04591c712d65bea05ec72b0b32166c027811b193e5444045853d017a5a1499482250061341e38a83309a071594ad74b6983962da2198c1a501420cc2680d45928aa39ca67fd029204a17cc8154ce39dda3bac3008ebe9933013467f433186c60d7438083310aa6092c973844d1a02285a642c0292e612dce5b9976322392dce30185ff22292c5e0e695f08dfb1bf484d4ae985220a5c1af49ef990a0d724eac5ff224d018e2498062926b04ac49a87aa924f392c7a181cf2055244600d81b71ee922c607680e71b011d8e77196b51dcd1b866038b688dbf008c037946f0d074b9c50b4029871e0cb436f86830336067c014859b0e2202dc000833f13aa600469590e31de6449c6f18fe109e20554048910902561324ad087ab22221e549a38c4c8d071a0c19689d48d071b840148711093a000419f86670c6e1a0c2a9870106be53ec91382210ec60c5c871902f1de6431c0ac812b04f252323b1c029093a1b8434185530e0214fc49886668d0700a405b80010a960cb4388870306be34acb3695b50d051b860148711025e000433086e1062e187424e833f1a56438c779815502561eac40e87630aa64424380891126ca44423b1cd2b0a965a2a37ed599218d1b8633286610c3a00a42cd8711093a04bc000833f0dfa154c37c87010a7a14fc29d936506be091444b86e109ea17bc8ac8f2b234246540aa8c988dc306b43b180310dc2022a3b1c04f00de0c7c779942f1f051bf631593288dc302f46834029825e02dc2a785550df21c0424b89d506be18aca7d9227004600a462e8c0f06f900a62a7870106be155431594fb044e00a424b89d50cce489c29e95c90a7e1be438e94f50dbe0f7c9e1812f016e1db4364864d2d9a12a4a6b81a309ba065cba685ed124d1b7e1b1835d0e020cc42a9862b29f50d5e37086690dbd0bde871902f082e43fa179d02f01f3449c06ac601223500061c7800081530c341838ac680c70414031400185ee5fb40008357093a22c437c87010dfa14f429f85390a76152c1af835d13aa166c06a819f01520e2c0458109057e139c10340a9860203e43b18c0f00de038c08480fb13de1b4417982f90152528a4f7c4f50bde383c79591af1f820c3c4f740f986020874b278c5d1366013417a830d03da251458b8941124a16fc8dd40d586ae166c4588701000227541af8539093a0bdcbf6864f01aa0e2c0458ce30cc20914bbd89fd017a068c0be95bb06f903561ab859b11621c04000835f0a7614e429f86fd0df212749e1830101aa2ba45b981a301f226cc1be4ced8b7e228a5b9c197005253ec31486d32cb50356458870106be0d5c000830101aa068c5b980f980de02f407c8cec96e7) (q (ReplayFast.packedGroup 6 0x242e0db95869213277474c905d036e3eaa277c497049a13ba47ccc63112a23860228e20912b00dc68647bd838a562237ecebf202a40b413d8d4683eb029c0fa81968df70b5420546e182aa054c0a58f448d3306dc0de89091f0d13066518ca0896f1b843af8b6888a311fc22143339dd6446488190db06663de2046c08d1dd5113e20e8ee48867013458142479dd63bc46c98ee3048e3ba21cac037090e318cc298f6886bb09cc653835980a2022a199c28719d50a266e282871b6d091e0ac8287090600f2061cecb243e3b047538d8f1d9e3b1c0a783328177301c62781bd0372387a04fd02f21e610748714005a9aa1db2000cc85000a059c00080fb043e07a40f194f0811b50bc7bc4029838e5202000c08d000a027cc0080bb000228d424984990aa9000600080c306b2155424981090052000419f852b09760a2473d8ef32c42508c12343598aaa124c0848029000214ac6f18289adda155438f876d02ca483c2458c6c8187042419f8167093214ac10f84bb035a030caf882891c29030e6c9942f1b4502ee06180bb0a9e1c041c7835c8177001404680c30352335c05d42ed81ca03c473940bb800200a4002808d013e600406181a905da0d6477980bb0f261ea43e58f8286b31c5406193ea86ab121c1438c6285db02dc6f08c511bc6334405e82870e2a374a061c005011a027cc0080c31909091e3e5812b02ae3dea061c19b0052000419f8167048e06b410e835901860bb42cc804f0115030e0cd8001067e1a64779811306aa030a176c02900020cfc38a82ed1dd63bb470a8af7098e092a1accdad1b02364c6ed8113012e0d54b46424782ce066c1ef802900020cfc10f80e302520d6412383638e2a33221acc3df0052000419f8247067e1c543b68cdd0a96271c1258e731c2a39e47128e6b1ce2121c0a58333850e00f2125c035008a58843c987a904963aa47758ef11dc6053c64b412982ce087c6f08de30e2a332490282870179027e0468005011201cc0408085013e04a40d489ef0e020ccc10f852b02fa2862094c0050336023404f835901020224000852b09760214040821f035a0cfc1b195f11c76385473a8113012204a43d287b10f7a05e42d08e7703ce56247124363835a0cfc6d68d811b263774089809702521e943de81790b42377c0f381ed29e10d66040807301120c5c57483590e020ccc0cd852b07b6286204fc09f065a27ba1acc291052e0d8a176c24b02420a26a178e2484971f2c09581551ee104863d287992bd1027e04f8120848f1a64779811302521eac3ca80ba817b02f46c9412180520e5438f40bb9cf6446cb119126813f00140cd808d0052000419f809f13561a64779911b1cf6378c89381131982588a04fc00503360f7c139808d005200043b68715013e23e405d8ea91dd63bc47768d931c2a2bdc7718047090e588c01a814f261902ee13980b7067e02ec08981290f561e5405e8121138e152ca884121ac42225473940bd9b0237846ed8da301d634ea05dce3b1fbe3cc47ed8dad01ca34ea04fc0850102001410f9761062d0236002819f0052027c04688e0813f001404f9801020206640cf802900020cfc05d86991de6044c09487a50f32030c2a7870106ba02f490740c382ce087c05ec1ad22365a3c73d40bb8202067c05d854f0aaa1c7c3808165017a114422794c528dd02f604595d30046030c973946e817704040b387150b3256dc1b195d30046030c973824a813f00140808199033e00a4000833f011201cc4f7870119e2154ca41861d048e0d8c146829719c21a64779811302521eac3e686fc800b00a405e80050356068c1ef809f014e048405d81a309fe06ac1398081011200a4000833f0a5612ec28084fb051244446f1902f1de6242c895428987be1db4395876903ea345a121c24301da03d46ed42439b6a03c481240bb805202f400281ab07be027c0d180a70242321425b800106b202dc19680ba824301cc05b831705222ba437d8701066628645158553191210cc35c82ec813f0014642809f017a310c0d581a3000223e4683409f800a02f46428001013e04846218081011214ac25d8e7b1bc640bc18a8f82824306ac1ef81a3010201cc0448029016e000419f95b10eda1c5425d812f0e561b3c0908ae906be1c0c14482432dca27f4260875f162e347c6734b179c9636d47a18b17204122c64588e4b01ca36d2090c70119b5027e05e8c850002326465a40098012048404f4cb5810a0204039808900ee0bca64cc00503560f7c05e8273190a00a4000833f0eda1c546218d0119c6351c68f875f1a49205610a8d30824734d472a412181e203ac6bf409f9b7e039472a400981da03d40738d86800b02f404080730112002404f8c9902460484b14855313fa0014121835e8243048c05e800919322ba400082f311f20482091c0bd0012326482a809f02420674039812304860e541af412393fa154c0918c8a817701cc38a8cb506be1c0c12189fc801300a464280bd011204841ef819d188633fc68480bb102a0022684c00105e623e61ef8085016e1db40979511193e1c04994828911f133fe00080bd024206746218cff05e60e540044cff817a04841ef8089190a00a467f80bb8eda1c5405d4cff8002310c05e812107be1db46848cfe988702f44d5c32d15d11d8e7e98e5d03863d52090c08100e6) (ReplayFast.packedGroup 6 0x407c36b903c80af55b4000835500ae110426083e10752105c21090f6888340947a68ecb0f961e943d88c87033a3f2c1f087bd0752414a02bc2292ada110402b428985d603d436b8487050e0a22220c229016e1cac000824f04924b9c31680812ca61d6c2108d0e80af000491495c3049e2054973905500ad0d56ab6835508820902260c41d084243a2220c417084231ac87b4241a04a48a47a68ecb20ea40341a3965f0f560c4418687cd048239421aad56d045d0bae825841d21e10a26631841d1ee508be11780f505120d5436b8487050e3b4c6318f5685130a2417584211f010bae17584211de10bae13f80f519bd0a2607a86d7090e0a243008f7c851309fc6318ce2845f48a411780f70dae148465f422f9d7e04ae2918d4680af515437e86d7197d00263b5859b0b32000402b828905d6002409587110b32166c3b582eb0e2a1cac26084410346154c05b811f0e0214f411781aa88833e2c77d914b227a427c2208dea89831cac219c0b7035624d40d1412b8b32166c38a810302550baeb368291086606ac58181a2825704ac18b840706fd0b86a6e8782824300e430f84832ae10026144815900ae1dac2cd87150b321c443958001016e04840d581a3023e0b842a986330e0214f411780091ebe3b646e690b1216e011c08880ed09060a1c3c4422f8216316c0958687045e56d41f08073030e00c2004c4e7034606ac3958001062e1ae41f082cd07620eb4952850700122a1c1a38d310d3234ca170c0b70e5604840d181ab0ed6000449a41218ed6166c2cc8001020604ac09081a50142217c03982e10aa61c044fe822f055a0c5a170c711020600043b581210d0616642cd80b702561c54a4184db09c60c5c36882e082430484574428b92061e64a4342898002015c260876b0b3616640d581a305120a442198b0285130bac388828905150bae38a8db7206e3d1476088d30f9612ec36787ab0f2a588472682eb09fe1da2145c0b70ed6166c38a85990e2215cc2a9870106fa0144145812b13ca038c76588cfa43e318c7a645738e5624d2260d66d09810b86395869b05c20dfa260c5990b36040c09587110e2a13042ca85730f5b154c380837c8ae7523cab690691e9a3b2c81b9075201a11f43e58c63068e15cc3d643558c0242f2171c1bb037206dc6c2875f1b150a2613f8287202108ee02388e082570144145808a8187187c53b40578ed6166c38a85990b2a1c440008057086609cc148828b0256030c144823b0242068c175837e84770694175823a851311fc24384791e32523c78e423b84760a241aa8343082e3c1211dc33101ea08ec144cef508263bda061c51b1d4e3b047678ebb1d7a053c01c822305122b64061959b291e3b22144cec1000204840d28ec305d6103c762412b88660a2c148827300021b84095828905c604840d182eb0a4203d463188cf068e105c7ae48cf81ea00dc7c88da51ed63e34c2984c710d50b8e07a8cdf15ee3d641a58f84851303d4219828b04e614843008c63112a01247b6412b902a0b8c095828901e2318c7a283471e7d0a26a148db282571b8401b812b0f5a1e9c3fc88cf01e20a22467c3891b6d0b8e37080010242147417148158a36487c2438479291e41aa28ecc4b062b0d141a3900885c700dc09587a70a460a266318cbf30a63d02090c0b70e56067418b905507c21b44171941d2d9a268202bc0b70ed61c54388872b0002015c09082890356068c581881506620c5428e890b0072233c6be803d1c3224d627883af07c1233e02287870f26233a28ec51d1e020a0476a451d84fe0a1c76f43158a3a121c70d8eaf062a366a485cedb1c2636440228035261a588a467c51f0c0258846cc481582423b344678e111d4e363c7608cc71d9d0a26000966d15d2069442f827305160a24431881506aa0d0c3008f0890c7218c76083431d750a26144890b090e3c2c20e8f0092170a241988121047620563008efc84770d5411d841d1d5908ee728823a86ab107476b428982423a9c7608ecf1d7632b40a784870b5a08ea090c0eb01ea384202bc51b0ed6166c38a85990e2200043708289102a06ac0d1800906aa2c0c290893500ae242c0908f9105023d62090c7cb0f56048474285ad1cc104860db81210c0237b2485c27f050e3d944858e66926b00dc6318935068e3e347138da52c4601149864b038522092418b83e12b860ab436883ad05fd24d663180371b42388c7b084c7008a21ac3c143558a36002449a87cb0f561e545818355207236dcb118e4c9607420472d96231b8924d628d80091a6e388240ac76b020659b45748815126a217c1398b03090e0504851834521552c0e6318af70c023e3257bc345068e3d6a49ac4c1126a318c2438141202124d679f8f4506863d1a40ac0eb2b8e03d41a28e4e85131c5428d859b0b321c4457b800905120c5c166881491f30eb41f042898a360024370812b0f561e5449a8b0311f2147cb1082889607147424396211b892bde370812b0f56040c2918af70a421804581827310bd2c0e01b923518c601147184af78dc2130429088f8898309cc1ac84c095d30c5c42f83e10da20a2c157840105fd28ae07d815f30ad28668128fdb035e3de24eec9dd1fb2073479849ef9cf63f840e18f8293bb07240e18f7485db57a4a2b8dac817b018417680bc935740bc73d81b71f05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c21080590076120c8a9841922721d7c66a403ba5ce12ec01d81211f1a090c0a983308243011c0a68ce8807700ec6d28df1008e0534090938f0d8a372c216827d1bd10166973913f1f1208ec6318ef8801f0904007903d08763b02007d2e709760904095800f09063d4c6e29081061a1054825805907c2484c1d68cc51fa1003e0078d9f1e9e2c64121427da4625892121d66505d60b82007c03b008e053c362938f2cca1e0c216800f0f26206405a84471b8a36f430f9625246236ca095c4bb1e964194095823b8cb22412095c14f008e33a46dd403d80021c4438a8009045e02fc0598057048200f411d40b3850a09f4141812b214500f638a8711007a090c23f848305c656c407f84211be23e440598e8485c710848a54247849200bc11296248487090c2108f888487091cad880ff0842379c73e80b3836e0c34183840a807b090c01e82e32b6203fc17784211c4e01140598f8d041e57ca177c4211b490b8e2108f910dae3e2a01ec03b008e053401e95b101fe0b8c17080b308423a02171c14d008e1e1c3ce82e308420c1c0688d82807b053402382ef05c200f4210914685df10846f586d71be1090e12182ef1f123ebc0ac86d71f5a56c407f8e2d008a02ca177c047029a091cad880ff0166108473e4247884244f436b913e848710846f3423b80ae08bc05f824100121c543889229048608ec90f905f090613ec27b8f531b8a396c84281cf2be6420211dc7110e2a015c11780bf048200249148243048e0bbc7a28f530dae3d34ad880ff0476388458c80b285df48a4177814f06aa40dcad8903901fe3934af98f8f039a1d7c81942ef808e00f417090712b6203fc0598e5685c300ec3c3879309925744007938e848f37146778d8e848736ec7a59065206a011c0a786d720c256c407f8e53011e02cc82f84f720c659ec06687910f3502ce04780350f0e0a2c3c983050165090607180f301ee03a40778d7f1b76367c6df95b1097613fc27d8dc31a0636f2061cda31efa3ddcaf98e24817f08bc02b80090ed61c543888001018612ec27381ab0346090c05f901f1dc63dc487082410502091a05fc0bf05de056418a8ef11d523bb46c98ee9008e00d424182e0862b00dc1208da31f023ddc43584832cca1e0c175c79329810906631824109f60c52121c4e71162140427f88f90ed1030e117805700121c542cc87110002090c0618ee321b23dc487086e10f96120c02387ab18c616b4123c12b2115030e2cc800900ae090c117876b0e2a1c4400080bf03460bbc0ac80c3066656c407f824705d50c563e58c630f4a09043cc84f71a4e348c69042eb85de113c0ac82eb1f023ddc7128f73090601141a2889485d7318c20e82eb0906439a123c3e1075e0eb41bd42418482441c23b910e8483120c23e91008187146c061824718c609046d142ef9d7e408c7a18ceb20590a261d483e08487038c2958242817f04ac05f424198c600f47bb422f80ae1dac3958001086508a6424824f0c361c0a095c2732aa2329a061c47f090e441a05fc27f050e426202bc0090ed6166c38a85990e221cac02b812b045202fc19880c31df63b8c7808eab191e3be408280f3050a011c2a9852b097604846728ed4818710843958eeb1de23aa47748c8d020a0a1c02385530a5612ec6728ed30432048205fc6e1018609040798289020a1b3c29580bf09761cac2a980b719ca587411782ef062a0a1413e90a2862b03cc362831522a645142fa84f722ad0c56079848318c6107c7c242ef883e44b2144d13d1f16452c241828518c509063958f7121b2436c8708d110f96120c08287ab0aa614ac40e84bb088e339418c40c380021084370872b0aa602dc12081050a5612ec97380bf09c21b3c672961d05de030c0d2835d05d61074144908d21ce011409040c3833a0f840618a1d07560c6c039891112d50bbe36781050e56039c06181a50513105c20e90e51cda0bbcade40c3833a0f8450e831b009a397c25b8e791ce20d1c061424189823de40ce8a192b0d08a602b80090e2a1c449148229203e3b0481e8311087508a6095805700121dac38a85990e221cac2a980b704523afc76581050a5602fc367961d045e32ba114c22924521cac2a980b70622090467288ce848314ec39580010482041429580bf0d9e58741178315061a106c56f8ad70b7e411a117c701000206741f0941d07162872114c72b204a3d0c816920d199e408c29587cb090612ec2a987ab19ca2074802861f088d04ae02b80090ed61c542cc85950e220004095835509b603d437084410dae3e4489f8047022211fc3c4827304fa329caa890a2825704ac11484210a36338a114c15901ea146c000855305121c0429e853b033a08bcae183e1194e5894a0e82290dae02a49b385bf0a3e4644362919c845308a47ef9125221e32cc883422981ea121c1ca8c630f4e0294798412b8a3648a490f843f045203dc095443f9d7e1b5c76742298a3632fc36b8d4680af00243b587150b2a1c44395956d016e13c402b822921b640dc21f91468883180486e4229888208a41aa80b70e560004127824925ce18b404096530eb617ec64a444189b61b841aa80f50882067427186d71995138e7b8908b21c2011c66144db9dc61b5c780444186aa1b8422086d70c02454a220c0f51ee2422c8708fd7008e0a04243888886ab) (ReplayFast.packedGroup 6 0x3c2f08196801f02b400480b7000a0164086819d0e8e166c0cc8717093a15e42e29277076a02ec03b88991926003c1ae809e82074d740e9858b1355016602c810d00120014000805d02064c5462341038bc2016405680090e5602dc08f810d00ba1d8408187170af207d40fb802b177a19844c6951d05ca1eb202ec3ad0355016608681030e560174254822726ea52ec00483b5015a166c2cf80af0ec21c5c2bc85c5000a57dc116808101c6066c0008371293a0be42f08059087a0d748d64059883e0164144435d887a0d72144cee521aa1104846827f2cbe055427c405d815a017433186610012043405b8761051216c444c855306e213ba144c009015a0174330810d016e02bc3b081030e560ff435c8bbc80bb001444b80ad00121cac08680b70ec2040c4b0805d07fa07de0158bbd135e263202ec72b016e047c44c822d00de01740c48337017904360568717000a00242bc92e53032139a081c0ad001200140fc92e52c9e1c5c2bc8103001202b40fc859b03ee078438b849d0af204344d9837e82070a6447340ad800a00242f680ad033a0a2439580b703520ff41718102815b02b414481aa815b001438d81a90bda002439583ad016e047c05685b12bbd02b638d92c90ec207d4056802b0a260dacb1242898352002400281e10336059c2cf8d7b0ec21cac964871b2bee040c29e85b128060dacb1284b083530014bcc41a394f6292c1e78a6e818312a4b3340bf817e44aa004c00500124c542f6800103460304afa94010815068e00080090bda001498a872b2f32068c0d495f50a520a2411340bfa18e18e4888400f817e003a26dc223117d002e074800a8813102479b8e41039a3fba204c4db081238ba26dc1c903863e92081d5df0e35002600481a50012136c081450793be16f45064103abea04040d4407782061fb403980768a031a347fe44e7912e239a271c1b11d31136e00291e685e71d8c1798e47036e3cf2260d5f11cf50ebebed912a85bb0c1c16e4009800a52b400442f3836206bc71b42e185c22a5c2df8a9080130ebc00490552bee068a004c5c5000a5e642cc84c1034633341799127235a51542908643300a3ff4793830f00110bce002976d05e6225c103c0a90b7a081a179c5990346333417944c1800202bc260435d8a4232ac7de835d1e4d1166c0284591ff910260e28e92875f102426d408d875e023226dc00500021d9433f92e3098350041f044b7837206f471444b1815a144a255d555015a1452239c5bf12b9113e7a781cd1cad10fe2549374887b4d9c2df80a8886712a435b84ea883f10cc22043a98956322c20d4227816e089a199cf53210a071c7e8424b8a3e2daa123c1ab035208b60b395ea81e70c64079803d807a06ec0d78fdc817b27f405e422789e2139a0a0c60d0c1e30ca094c227049d001638a8595000902f6c0e803081575754ae98196800b000400281670e22091cb7295c30d92185cb3f821f020203ec084806f25be02bc21e841f0e5606a495680ab09ce18cc35c8bbd08e6100409480bd075210b2094c167043e042408084e70252147c2588ad307aa2e12094c1290dae4d9c05485bf22f904a60b3821f0202042496f89c7025102ae123800502ce1c44bac846d255a185c395843d2cfe087c08081a9023e0004b7295c30d9203ec084806f25be02bc20f84f1064208b450080310a2a02ac0c3965b0ebe0bec34e83330872059c96f814109764b9c125944126ce519c219d441078a2f4c9a98aee849704a436b93671a162412094c167043e040407d810901c64b7c0948441049639b20a0c439028251049b396d321f23b9c64d851f087d050621986d719f64d9c85581410b8610fa219c4410865091e00281672cfe087c08080fb021201bc04080af0b321c4421e872b0002113c27386cf255a0484123875f0d7211ca258c3d307a22bf2239c553035202dc4d08bbd143a0ee2227d67f000a059c39580b7043e10f408081a9023e1cac2a580b70e06491c0b3821f01f6042403783370d9e111e500851286670ea402c8f991d1645740e683328883423486a83471dc910fe5c285bf16f910f6002841f000202bc1f0843b87fa509a219c51f16d62e145be8a7107ce4f42216c30d060e2afa199cf072b0e3e6205ec0bd0665108652683cd14b5107eb3f80050e2202bc664441d860e0d6a1b4c0b706d1106e01889fd086d102e1f081a48753102c1d48f07068e429a205c3a9068a0d0c76c43af9dd6436c1a3909286c71a8435297268013054c44440058ed61654388800902c602dc1b18c9f00090eae38398268753427c77d834b225d0e560dc81b71d250d761418c62848713241214355a02240f48168ecf068e10f2015c02b2db50cc61ee81aa86330c640d781b51f7d0c6679d81bb1ffd0c560e38f4c81e71b5c07942ef80020f82175c4a90a25091e3178633048e263205dc5ed2b0502ce05d80b285c714fc29d978e85c316f42e18aa880af067402b427d838a3f1a120c6b7256d03ce07981af036a3eda11dc1bf1c3d08be183980a825738bc4bf8fa482431b3c28a8511096211ca079cff903763cda05fc0f31a0102ce45e8c071c7207347974059a882519a007c00f1a01015e28e8862807b3cc40da8f7e807738bc36b8e34801f03dc67b400980021c442ca85990e2a1dac0048057045e02fc12080b3007a)) (q (ReplayFast.packedGroup 6 0x24d6096856e924f1c1c601490387d255ac94b46ffa7424ef21fbc9110dfe0fda145c0450515099e1338cd88d2b1a2c34a85148837280420d4435935e491c21a48f991f217c448141b1836257c248cc2790506431a074c28301d21312488d3fb066a28741e0490f93ae53f214cd5b52e4a0a6438f43cb93f658920d1c3cb0345240e48191229217125c4d947bd87661db226cc01f00460adc26c44219fa639740e4905c87af0584af243cb88420f2c1eb8a8a889f1ef4227976689bb13749d74907869650ba482d1b31f7a15848cf4903a23e17fc81540e1ab860384b3e48f9a24644742fc90288c4f189c8c548eb8d6e063a473cb73289a40942fe902691c3317c9dd40cb866e032a46dc26f06fd024e04a809310e5234e34382f8919f1c34c1c875486c34aa4474428985120d820fdc52f03f5207627f8c7705f105f60be91f12c7e207245fc727120d22f635f8886903b153c29e8555279a285a1d3c3a7103922c6297891e912b0c341e8842691130fa4544486b87a20f1c5b648638d421afca3946818e0e187a0bed4f502f9104e209941085c70b8c34048498d5e51ca41bd1fd0ef2320a40ed175208e180c8b7436186c220742fc85fb23490d8683c907f0bee41c2144c36105110e9e1d385ff0c0245b240ed1ab0c0646c2340d083236617e48dd462f8a76107c2da4627a30e17fc82e4413a35241f42fe907685130a244b3907a85c70b8c34043618be217d42f9906e851317fc30091a682fb05f43b6841322fd0916382953a82fb20740be85bf07aa0f4c588800115ad05f63b6836102fa1a042f78289250d05f6122817d109110c69b6884f05a505f6317817d0862189c5bb417d8c5e0d84122817d10910d864758361183505f6b6b94431a5214bc1e383c507d21c349cf82d310c2213c0be8ade848b18bc122843116ee2074313c3d115dd10c60008bdc848b091440e43a7a08a17f482142458c5e510c12283618b8e10c2122c62f28860f1c1228b1285c717c42fa907c848b34a441b870d07d21d5445b931905a6213c1e3817d8a5e153c0d2870105c615540b5836102fa10e41d385af046227f4374866b048a189c06d4837878e0f1456f462f906e212441b876d0827420c8d984130c0617e48c591ad237613dc2f7919f03f207fc1008fbd0ac218ba424c76d22fd20de2df8837103a0f545734837879220763b691790bfe41323f6c7ed1005205645b87eda6321f66be287fe8f9b3ecc7e186391edd135e35782a309ad1ef63de81b9036e3a523decfa7037a38c2332c5d10cc91eb696d963c8f23013402985108ec709b401847618e16243a381ce9d104d1bf61f7821518ca4a7203ec5bf00f91bee20394f08d930fa41f68a5e82f71cf40bd873a8d8b1c8c385938b258d01f6c0883e90b920034c1188b30b4e1de403e46b987ca5f5a34cd39f10a91a363fe91ff00191a0e303877d05a519c6459800c897f1aac25f46658b922a9a1a8c8a906a260a2330d621291625ca317cea31f7a3ff4a35908289f3059c96f445d8d42498462943318d424a6a0dfd03b037e3eec0db8ea0865f4ee439e431988f231d211dc9dd09f1072e0e587d9065e06ec11d410d911e11743db40c381860434b4b431586320cc436b83148c5b0fbc46d461f8d7e27a21ddc7010775186e7479544839705ac0e546178d4e342a30ac6a5106d16b635189fe84eb09d4a28458b87da4aea09bc14b026d08f613a823c8ae72a6c4a644d18d4613422a9c6c12dcd151e339895a8a3b03b448c45178e5a151a068c79d01a113e67378e25038a38ea00dd77d003638940dc8e4a89cf0fd427341bf837606fc71844ef8df643fa108c3eb0421139e52a83a088835abc22085f30bea41da17bc67105ed13862f4851089634c541f04441a10e18048d7443d81e2315a218c8eb1859107eb9785ee88171b4cbcf9666876b3f04707900123763a94aeb91ae875b014c01889fd0862154a1aec3ed07d22cda1a1d25524ba260a199d5c327320de2198d08520561b5c83943199f8a3f4436b8fca85cb0c1c1868ac4851305fc0c585ee849b3c2477e83431db5091e5bf8651170107dea7586dc83eb1a7c35280da80ef01dc7e98f55038e421a0d4c1a9210506d607f938680ef01dc0d781b51f8106a66e384c920cd04360df81bb1c6d040e07580f71cf5030e7aa9087039e397205dc319066502b6350964b304d027e68c892680ef3cf40dd9000807b00f4b6840098012001493c405db03e4132015c0e10d35006612695cf0a25003e6e39083098e41da004c00900320014007849923ce178436787650e5602dc66684e1296a0edc5de40198bc2001444b800f0bda00640028009093213fc2bc805d015e4c54198802b08aa0c5c03b89ab040e4daa02ec00f00ba00041f09655048d017600c80050012003cbcc87610e560eb41db84f3016e1a6c35c8529048d00662f0800f0032002400285ed2f3213cc9b886652b6a1cac3b087170b3613fc24c857900ba02ac000810907c2040a02ec615076e1a6c35a85170212017203cc0591f050066004800f003201e4294822d035501e6b2a95b0803306a42f6800f000a1c6cb92800909fe15e439583ad033600041f080b7262a4dc4ad8808106ca178412884f1112e01dc4d5820700f200648de4077845e030c02cd5871de5003e395800900b217b405080b7023e) (q (ReplayFast.packedGroup 6 0x1b0c571870d0b9a1d4445b886526e22ebca948bb28f7b0fa45d983e90e960d7457183ef14fe0f8c4d886bf0d4a0c3445b886524d6193c82c81172a522ebc9e780e181c2570c14897788b6b1d1c1f483ed07de10043a5835d07c608d45d9963f175e1d2c4d886bf0d3e1ef445b868710ca4b545719529022d10061ee929f2eb629821e6c5d107ea0f3463284e5114222cc90043bd8b7e47aa18dc3c7193d08d665283bd17d610045f685b5046a2a3c4e5831b168d272e2f692a4846b08545bd870707fa32b45798235168e27261f5928a846b2dec579920711561df44509299042a2724a0f807b2dc205ac0ce818b0336570c2e28be30b7e4bbc30485a91b823b34807848501e214dc0ab82350f1116d64f9967f151e101c1f08cac88032dec1de8beb0e0e0f4c2008bab13e601f419183e917c659cc272870b110622cc5f3964120b22f943278be90d4e5f34347851b2e022a3a200c3bd17d62dec57992071142475420089cb0b6a2a3a4e5c6af0e0e0f4c2e8969b26862d1c4ce8be68b6b272c0bf941f25122d1c50783ed001a2f8a200c74b139616fc5f1853b0316283c2da9289083d0ef65bd89cb08020ef45f68be915e60c341e8881117560f745c997752eb6271627a85ef062e43ba408c6bf061a1a941f482a32b4e51ec440868dadc6180436e43bd86362d1c1de8bab15e60c8c1e2967f151e08541f388272392202c4e244018d1a2dea1dec3dd077a10046568a8e8d1b2044547868d1d1a2f8a346c811151e5dd45d5952717da0fa43468af29023272c5368bab07ba2e4c5f18af317d2172c657821507a2327c405881123aa1df400686070c122fb42c6851b0ed602bc9b04a6d87ce0f141918af3104e2fa48e4880b193d2716b718be890cf1a3c8eb8c9e8fef1724536431b859a1fdc5f589f3063632945bd431b97d20c1c1e99485115a1dfc18d8a8f07d6219a3fbc0af059a1dac8f387f7151e2eac1f5821507fa41723fbc39713e62d1c5f483070fee2fb43b5800927ca1c745bd83832c991fde4e489c519661fdc3528af28fef0f9418386c1054e51ec2138219084605643a988812eae1b7414385210bf648d43d687f706460e224f9cbeb17562d1c4f98cb519460e0c1c7964d16f532d61e4864f17d2591c441813ba3fa1de409d86b899471c7c65a8ca317d932d60048be8995b1b3c6528b7b196a2eac1918cad195e1da43b2876b17d64f442f08be2996b32945bd8cad17d232bc579830d304132ce1e38af2995f0f9c1f58bab2c6e2d1a656c3d115e532ae1968898994b00045f44ca38d8e0fcc4578af299434b1c0d34c9f842a5b8a64dc539156d32662df83c9264a169a64ac76b2f31324e3578738991f0f8c8fb4c8d8e1a4cdc2e9852f24e9322e5bf85ad173d3226b8d8116990f1a4411893ce990b121423f912109e24422641c3d527460c349464c7782a20444a4a40a981525c4a581c6a30d622c9a543c8971491271e4e38a87160531d65ab83071851030e0da80c2816f02dca57402b816e00aa4f4c0b713d1136605b84d887af02dc1eb44dd816e13722c2c0b70b0931b605b95e4981f02dc6074953816e254a4a3c0b7128d273605b89cc8ae702dc2b94807816e201a635c0b72de5318e05b97f4977b02dc5de4c5f816e596a62dc0b72585028e05b80a2823f02dc08f4c51816e554a08dc0b7023513c605b84f0913302dc44c4c4f816e48ca625c0b724551a6e05b869a988f02dc97d4c1b816e4fea079c0f31836175461643159542174c55440f38bae5f0a05dc0bb0396511401e80f30629310e05b94e283670f8c0d9487b8b7a21ea3d6c6c70f59285e3638a1691f3163447c409d87920272603c53d278d273e1e491fa80fb0f2403e450d8d82273a16cc3c705b109963668264893b12742864003800e000a1f8c3c907e1015e0cc8056915f1abc457401184fe0042376c47b0dd9273e1f2924089b700e426d45078a0e16fc2e189ce970b5104a329466899f1b4c2674b8180ea01bc295435d86ba2d341f28bb6923308bcb8b442193fa153a0dec919194906ce21081bd0366391a488c91106f509f65c08b8504fa3d1a601d17f22f217f48b94b85837206cc7994b81a0823e540d78fe896fb16540044b7383fe0bda3d1d11b222239ec88487a31fc12a4677390d7068e423a2fcd4610bf22a425b4c30725ad2c6657085c915ad17e62fc85f7208510b62169714960745dc2b08f9e8057548414a86b500552bde11c86ab059121ee2e3851f10f52ba61f689ff23ae49ca56cc0b12db929b69cf8a6c952345c430190488f5b0fcc3d697d690f31c8c363829f10f110fe973952f087d2a1e2ae85651f352606328898094ab507c5a84a1986062c1a50bc3ed24e648dc9904763ae7633642368762914b0cd44524a0186060a7c16149ff87da4ae24f4c9fd27f527763528305053e0b1a4ebc2a3054e2b2a4bfd3e529e21634baf46c58c1e1b124aed51b0dba02c424f97e6896b5fccba542678cc6099a132c26509690b7615383e505b9150e67c8542914b47044ae9418813b60441f4809d114a48f44bf49c7a2d2459c2af8f96935709bcb42497f8a0a5bba4b3c6b512cd25ce308853126050fc61f283f092d7213c455941692cf114cb58495d825a50ea488d6c9070106361fd8335031a4c1c488495ba2f23e842af9180929b4d1439c86af01b5) (ReplayFast.packedGroup 6 0x1860de8fe1043601820dec0411f06157c0d68115026a1ecc3d381bc80c3077c87f81dd1cf601047c1855f0b1a17140408ef3022217dc88d810900c2022c1ac8541057b431c17a82d512a1020604080591f05088e1338434837b526c77940bf814a3bca044cef3068a50ba040c041205e020489383830bea2dcc8944081a1c606f481780f921c60a4c14d80bf2ada0ebc884822322560204044808513f6431c29584bb057a444421793932b7d0af687181bd205e449c27b86de844744ac243848303fb446cab69108817f438c0de902f0526426c01c8081011202144fd90c700920a6c8958de3017e07f4111912903f208047f08e7b057a121c23e911b05db13dc88842bd81da09cc3ba87991135088e87181bd295507f6817814d06da3e0a05fc1bd205e378c149909b00720204044808513f6431c111829b225609cc0d690ff057a39ec02c8f8303fa44a417680bf02a63bca176c48708fa446c27d9110817f0af473d80ed218e01243ba87d30bf6097488d84fb017d01660d68058857b03b4863808f2b8a1e743eb94da837b0204044808513f6431c14981ad037a07740cc81df033639ec6f182bd09dd06f606780411f060204044808513f6431c0d68fe1037a067c7798de3224e052c04882ed225216840bc87bf0f6a516a176c0411f0607ac0f68e7b21fe03942b141bd80823e0c149909b035a43cc4838ef2819f01047c181111de5018677984750932124c2469121221244440ab842f0aba58aa020cef3006e057c6958a2b0c8639ec02081e5197653f4071810106da446c6f190e302aa449c1bb83732c4606f43c98c850f0d01065158e7b21fe3bcc06781ad03b6079c7f091290226025c17690f30732103c46e817721c601843df87c106de1f5c3cf8041218d0bb67f08097022606b40cf8de3224e03942d081790f821e7c17640cfa1fe057c10f94fd01c6040488d8de3019e3f840e4983f224d23760e48399081e05dc87187c106de1e7cae290c6819f023c87f819b224e43ccb11840f0f1e438c3cc836f218e0b54067489d85aa431c1b782f6912b126c4d9485ba94a588a417cf830abe31da3f6c2152b0d1ef614d89f6860b0a7c18285528ec73f3422783b70155119e1f584668ea3165438f45838da21d922b1c1cd189257122add34d18d915663578c932d220b0a2a0c04f266514762b185591f7114168cc855b1f6513162d6851c880347240b883e70a0a32021cec39d0b5d0d8e352830d06bb1f944328c86814f0c341ae8aff2cfe0c341838ac306ba2bfc368830106c62b8c9ac807b283e029c134891d13d10d8e1868a4f08020f9c186835d15fe0c1c5618407112e0d8ca108171258a2bd21b1c30d06ba2bfc96d88ad290a1dac57e435d861a1afc1ae823506c62b8c0008ad3078a0c8c2c18a4f23ea2bd42a0875102d62374481870b0b8a13123a8c3c523ea47cc57a4583861a0d7411a891d060e082456144c58b062be21b1c30d060e2b0cbad836288030004569436386ba08d4186830715862bf41b1800115a61c1c1e982b5133a293c9a18af886bb155c18689b111661de4068800115fa521456942ab8c0a216c42b886524e220bcba54207ae76014c3b140d181a20f7494f87bd0d6608d4068870d05560d7492a88b70fca081c5278a93000229c4b3c8400840f1d4411a82ab0e1a0d7492a87bd0e9603442da85ef0d3a1a1c2e688bb0efe22e43e388b710ca1afc1ee82152d3205ac0eb81d5008a04c4bad8317040e1b741a184290a42148c14384c51ddd1d4611a82ab0ea21ef4068868707ba22f40b596988f7b1d24068475181a208d4155835d0b6a1c3492a88b710ca0f74168874917de19fc57a952917e24f5cb1b8b488b6b22743438748855703441ae82350e1a276c5c98bf30ba61d5445b87e505562d3c5c142ab85a22fdc57d96792eb62d2a068c0d1055614c61ef940c85570d7411a870d05562e0c92a88b710ca14c4155823506ba2e0c386925511761dfc45991fd116e21943f2897515a6147635f86a5078e0a8c16c830d277a1a4421186dd084e09fc24381590a3914c615c8ad285570f141ae82350e1a255c2989255055622ccc1b8ac28a631c3457d87fd0b9a4e82155c2350e1a16d43a883c506465494440880b1a7a20fcb37874b0d7e495446e88b323fa5334201891b122e0a7433d82a9055617342988b890f7a2bd48fa939102e6293c369838d15f21fb42fe856b0ace116c58d47ed8d7e238436e864f0602493cae197ba8f7b1acc62d4531922e246c0b582350a6614c4297877315ea1efcaed8179035a107a3a8cbf701b660e492a45b586460f1411a870d1a7a22fc296852f0ea22bec2da8af48ea31fb43fe45b5846a1c3419183c51a7a22fc29785310a6659bc41086d50e961afc92a969f11ba22cc48d816b23fa576c20182a90556107c3b981ad18f903461ae823501a22cdc3de86c70e1a1734c0a88b711761f9491c877f0b6a08545718bb307a24b64af889dc81a30d7411a870d01a229fc2ec82150eaa22ec3bf875116d616d65718895176503461ae82350e1a17343aa88bb0efe22dc43281ad059a26544cc84050b6a2ecc35f8ae30d4a0c3415c96e3137a1b7410c82170c02325c06f80d11d2916d62da87bd96d61d460008bb28b6b0f44571435d8e9608d41f483ed07de10041ae8a7f0b6a0f7c3de8543022e)))) (q (q (ReplayFast.packedGroup 6 0x1340298791098e148c290806f00a2010c02780730182032418e838b035a07b44738ce30e221c543708ca70f12561c0018e24898f147c262c48d0983278c25ac99101a112360268053131a47c406496dd033e0674bd641238f2228fc3b6875f0eb61234091967f11f9048e038806f009a013c0d6821f02451236029804d0a3e0bac4ef44558bc60322217d6c71449103e0298051146e102e365864c82a3569c44082b8804b008c012807507be25e40a889a128dd0f6e486830d13150ebe1c78c9c873349ec2f7405980de01cc166830700b10e563b5871c86e70c5cb5d801686c728645a8435991f2447488f85f5204d0d3e2018388805712a4000802a868b0134029864a80574b9c01591ee8633163c3ba42f7a7f20bb6004871e857b1a8c28f8271896a56a2110c5d1287d086e4c783c912e1080e82b81991bf908062e889ce83ff47b42e0896a83fb0c3435282a30c1e1af40fe880d11061a320fec72523fa1d3c2d183a283bb200c45b940e837b172442688b713c2169a0b4c1710b961cfc8f5884f17ad057635f86a5061a0a8cad383c705b222044ae412b87de0f9c5db412382460e540954151a3e258fc22a414f85060a1c36d4139a3fa209a09bcfa903863a5a09ac51f0c59049e82e84e31fe5028e05183da82070a7c1b140f9a3fe035635f83e9098a49aa069c407135502fe62883808113022405f80cf835a25ba044c089017f387402795871c6d022610a8e5c81034d9c00b407980de01d429580c880c307b44b74059863a005a020c48502ba1e12017c04926fd005e017902f0082016403089ef1f063f840e290ff136e438c0e39129002e3bcc03c8de3033e142c879911111b21e943d896692bee448203ccef3005e40bc0208f8300b201847f081c7225227bc07d80172bea449c890949b0f5613fc3ca960122350186017902f00823e0c02c80612252073c73d8ef30222074487f89b721c6053c09287a50f62173c09b4061a24e0184017902f00823e0c00b81991de6378c0a581250f561e5403c8e7b10b6588488d84bb121d01e6017902f002e449cafb84ff224217f488d4061805e033c8174059805e40bc0208f8300b244840a880cf1de6020489480890ac2444489380bf1fc206642858de300f2018205fc02f205e01047c18059224205440678ef3024a1e943cc80890ac2444404091290a1604d2044cef3005e40bc02c9121008231dc7c140819de60164890802f205e01044174079805e40bc0208f830ac20bb202cd127005e40bc0b3801729fa01e4017902f002e016488d802f205e01e400b920f098e00bc81780fb098101e6871807921e600bc817804101123e0a03cc02f205e01047c190e3029e00bc8178167002e067ca7e95f71de6378c0678061a236216c73d40599bc60404907402f93aa44840178fe1042a449c2fa91290af201e2017c02f01ea039c88d8e7b09fe1baa017cef3014a1e943cc9127042a03542fa912909fe515c73d4017802e448401789d5205d005e017902f01f200bc02c8e7b0102005c0b482f700b239ec017902f04021baa02cc02f205e01847f080591f0607cc3754061805e40bc0308f83029a039cb0b406180c202fc0b580c5005e43fc44e8202817f00bc817897b0f3a1ea405f406183fe44a401794aa80730534a2d402f835a01047c1802f0f3a1ed4ac48ef2805f06b4030912903d607847f081ed21fe00bc8638e7b05aa025c069402f80a2020462e802f059a049c0208f8300c244a40f08fe1022a07ac73d81ad007244840a885612222123488d810328a634ba01cc061225207b40f5802f0932123c205402f80a2018489481ed21fe07ac73d81e11fc2020409c9121005e09c431b81dd0932125424781bc805f04e48908051024e155c0208f8300c244a40f08fe1022a07ac73d8047010206b40178221044a426c01c826d135e444462e80970932125488d91092d1e10bc9bb41bda222446c884842f063104e6030912903c23f840208f83022a06b40a881390f6e04ca09cc12700823e0c2b0911100c244a40f08fe103d606b43cf81359cf613dca2b81032235049e030912903c23f840d680411f0604540939121026a04e488d81eb1cf61edc3cf80970206033209cc061225207b487f81eb1cf604e40de8051057906f60de81dd810231720dec1ad00823e0c030912903c23f8408a8127224204d43db881b0926123488489a7222104e603085e92251049e0208f8300c244a40f08fe1022a07b487f81eb1cf6083404081ad1a5616340b381fd037a146c084808b06b2431c17a82d512a2049c09c860b0ae21e9454d9283056a1d343dc885907060c8403689490fb61fcc1cc87cb13120d3a0dec1ad00c244a40f081eb03fa02040de805318b906f6030912903d6446c08180411f0639ec0d6911108f204347794061810201848908167037a39ec00b9490837b018489080411f0602040de85652222014c2478c5c837b03140de8061224206b40ee81fd8932125424787a283bb020462e81bd00823e0c7f08115035a014c88881dd0f6e04e20eec79f103657a4b4789a703fa378a0decef303ba39ec0de911b0206018489080411f0602040d6814b022215148888053091e583c6f194532bd106f60ef90ff03ba39ec030912102ce17140208f830102042424c8c4d06b2022c88890c705ea159416a922312a1) (ReplayFast.packedGroup 6 0x1d2c001806f00a60144026807300ea14ac3b684a92b6a005c04482f50da647449ab85c5076e26fc1ed89ba81130e2c49c830312c9007604e802107d205ac02980510112007496d88bb03621adc93e840b145a0574499409d80060224b768b80811300840b5800b01120fa40298051040216fc04e88af0d761b0c3268a03030223b204ec8c903022492044c941078e204451f4079800601bc03a8b3e803b50849de890c801700740bf8181001617140b5802100f202244d189cf141902262e28089137e0cc44dd408987d202740fd85e913e901e6005801d02fe07e4001804389fa13cc5c087290006007c01186b70d36123415b401d803a002c2e2816b00421d2c038806f00a201cc03a8043015623941cc88ed258e22cc42e927111fa16ac1ee84a123e2235a021c5c502d600840c588d507d2010c96d88bb277623d2021d3bd11910076038806f035a087c0d6800b00421d2c029804d009e00740c5844f07c610348e085c50042000c28d82150c1221542ed91d5008500760d6800b00e201bc0398075015601cc03781ad009e01c402680750ec61cbc010874b000613f4279887f0d3601e435b876c8017002c00e804f009a06fa00ec0cf001701c4037800b041a007404481df043d0226029804d009e080c78891891f4e461474a808f01ca04440a5856528d2033200ec00b0336008400e817f07c61d2c029805107da15dc124401d87da0fa4466963711a9002e010806f00a20134039808900160f8c1f688ff1199002e04480210e9601c4037805300a20134027807300ea086c472818b055610348e0801d11da434c7dd8ea1233641fc31c814d001646e4b6091228557014c02791891f4e46142b291cd11bd086e044816b004207ec4c888de811305ac0108053009e5af40c0817f07c6022403689a30b1207ec4cf4089830205acb5e83e301124b6c45d8021043649f450182ab2776282a155c0510b9a49ec4f3421b8b924b6c45d8805109e606a044d6bd07c6022401080030b9202ce028804d009e01cc8698fbb1d4241fc0a6800b2b6a448a044d3bd124900860018b8101660224010840f04364ea4508421b804616fc52396ed1486264c4a28967085d06c65c080028167000c5c080210166284400180890a36014c026804f0952290c8e8896d132227e42e3852f1f76466c2b082aa81674dbc044c0030042103c28d806f003e008c03a8a430a561af425484fd0112291c39496ed0d6e1a6c4c987491386251415b86a5061a123436e83e32f36220a044c021148618dc001851b0d4202249738a2517b6220c3bc93451bee284400094e92ab902260108a43004601cc03a83af0ccd008622a80890e56000c038806f00a6008400f804d009e01cc03a852b068a12ec42386cf0ebe17b40cb848d043e02cc466831d09b223d446a830707ca3f6458b8dd7036239ba064c21b01920f144df448d80a2013403995b505e903261e9821a8113022406442eb8f024db2044d5dd0e56000c037807300ea022436795a50a564c545188a3f13ea00240158a210cce19442464089ab4a022425a823524f217b42e182eb11bd12d604495dd0e5601cc03a89f10d9e00ac00493788113000c029804d0982211c0278fbd00a6467c2b2851b0ac2181442b9271096a2df402680892cfe282c47a81c32af113062df84c116fa49e42f08a0a8983000c0388053009e13147d98fb90bfe61042608f54898b16fc39884c50aca15848da95dd0e56014c028807300ea1b3c2f0850714064344505802b0ccd1316001807100a6013c8cc85f10bfe46849c684c18bda53f225ac053009e2412175c04d000601c402794fd10fd032625a8a428007000c17580c9009a01bc029805100e60c7c00b84cf071512d60378073063e2514186801687b701bc028804d00e60c7c00b82f507b60f8c1e98680875f00044b340c9819228fc029804d075d03263c88a430192178c505807d137606360bf818c85d7000c25a84c105d623d2260d2790bce1304038806f0bda087a260c009082512d6038806f035a087c22a8021003e013402787910bc2065c179448d80a6014402791a321a215843e6445587fa048a1d7c98d25c50bae2f68790849325b41f4894a83fb014402783ae80874b1c3aa870d13d9000e001873100861db2091c335260d010e029804d108e1e443ad875f000601c4037967f043e048c50585bf0085048e038806f043e1cc4029804d009e000409185130a0e137c22788d111ae2334383851f13b1048e029804d05d5010e026804f089e23d2001c79102461dac0018a430b8a1154505804313b60134029898d148603243a483b309c226ec1e188b113e1010e0268053131a5bb48f880c10e92262c1e1896513760c8c3d640038ed6000c021408d91025f3a021c79100de014c011804d009e01cc02184b52dda030424680c904920c740f681ad0716239c38a808c80871e4422a804d00a626340378073081e284435e84c709c227e426089e3098a47c406083e30e920f0c021831d128a0e2c0fe91148983189426044c788aa265a260c6a300a6014402697cf2e960c04267896c896b1e442e2806f00a6014402680730d7e0c7c267838b1ce6430c25a97cf110247544d892c727760b544af927b12a1010e0378073063e06b4029804f00da2454186910b22263de42b08cb91dd5000e3b5851f0982)) (q (ReplayFast.packedGroup 6 0xb40a18027059a32440aa8d2d06de341412d87dd1056117c6a1848f0f7a0f2a267c6130c1e0972037c3fd00de47da237c76b015e2df420942ff870e085c21240d98d9a09bc8e0831f05fe11bc06c809c898f1b4c34d44c587de219a260d3bf10f912d62a18a5c8923202c17a448d8eda0dca22cc4a3094a1dba00ac0152b091156c0b8782889f5a9413492eb05f10cf629f833d156d111e28f8b8682b712840ad4345868a06f2217c5c90a3e0092214c4a9139910862e48bc6869b12a4910869a85d75b8444b82eb069a1dac5ee434da55a225c3b582eb17960d342f38bc0869b0bac43d82152cfe2a2a175d7470b860bacb3f96e10bc2179c5df8a8117720d0628f92950e6e215a175d67f0b861ab4956834117920bac541851f07a608542e788a286831cc423983d503a6085443d8aec85d72f240008b6e8583153ca8f855482f716fc0bd4023804604bc59c402385d62d143868b410d7e26c445b88b30fca2194938877900462cec297936d166e0b045a186a11bee10fc59e42c185d62d145a086bf0e4647c4b768ac1062e0f0c595830d24a2146c21980b1033e5ae41608ce30cf20d341a0889080473a34011441b861a086a1f8c3d30c3d008e0118a5f05d62d140978b390bb210341f88b4115820c5c18690fa8047297c1758b45025e2ce41f8802305d62d1438685d90eaa22ec3bf88b30ef222dc432841b16862d0435f8421166e147c9288ac0884347c456083c3193d106e29d872d0e9a2cac9038ac08047008c175c72b05d657f42f3840f8a72106a175c6cf255a2cec207872b16722d04175876b168659fc52f821510f62cdc000802b165e320c56042eb85d62cdc8f38a5f0d9e1d945a08009255a2cec59c85c70e561c742ad9315168616fc21088a1253255e40b58459136e1402210d2ad16762d0c367872b1bee00ac59e42eba3ce297c5a092ad16762ce42e3851f0b7a0baa20dcc432ffd103e1f192c516760f8c5a08c95168616fc0008b2b07a60f8418b970d15810fde206821120b90fc610886c887b70f9c212415b8d461afc9c885c90a3e056a1e6d0590e26236a0adc2d3125a50f4470884f106a056c2448593043216ac269981710850efe1f78888876f29a453c95a915110ebebc28c2b0b8e30621d4c0d118010e660af94fc82070f0c081438b841e4bb4214413987ce085417a8c83101a1ba409c41518d7e05421a2c5bd0942147c63d431f828a5bf218ec21507ce1094272880c82771a841e483e507e20c1c09d880d1106109c18dc6012e9504ee1e4813a85eb0f9c18d42f38ed6593a155c6e90dc60f1ca8c424998ca5ff210dc317002d082e55b84910c8215fc9b2420984621a42102c323078a1eb2101c307002d000e001894283fb000c22341fb800610820fcc00313d107de001841a83bf000c1fb417d800605f20dfc0032d6d02f600180bc8363000c1d4419380061bda0a6c00313c9048e0018692819f000c62240c980060822059c003176102ae00183be813b000c522408b8006145a044c003147501e6001819280eb000cadb4073800628a2038c003144501be0018a1c80db000c50d406180064ad202cc0030b2d014e00189fc8063000c01840518006022a027d5790b56128411a404d8b22085c30340258d7e07da010c5cd0e9626c4650401f8d3e2f6a00ec6990c09002e35b815c800701440388003003e53f400e800b00421d2c0298043004a00840058003009a013c0e588e511a223242e492c7016622cc2de91fd11ae1ff48f883dd11a9014e010874b025e107c03c405180e2000c00f94fd0156002c010874b009a013c47681cb008704bc20f4023825e17ba00fc01d004a0074055801f00460084bba8117008626142028323078a1eb44af40238042035c2e68a032f1627b200fc01d2eea002c026804f00a25eb410284050e52000c037801f004601d429586b7095213f415b869a80a30074010820d00860f8c20280610a320ecc1e180891025010e00e97750016000c021820a803b0144010800b0e96000c3b68a3f003a016447e8969080a1232028c1fd00160274028897100e6507c067894911a22f6448640518e0e02ac04e80c90042002c3a58053009e0f4c02880cf00da048c1f1854d260e082c2c383210b8a267c362876d0a3a1412091c3d30e0e1c2cbb889ba819f0fec09140518042000c055809d01921c2c005807129fa033c0108051009e235419a941f06fa23341c1889f1191033e010800b0e960134027876d05e503260058021022e507c091895f07f624cc47682150b15027605581fd0016008404e814d019212b403e89ed0bbe280a064c021001607f4055814d06461c1c1cb80c9019d05360398761130902760fe83970192008400580030a360274468807307d226143618220813b1c1c191809d019f1c2cbda40ab80a60144205409d879a23b2039c5bf0b8625f48e38976803b01c4026804f035a53f4179400b819e002c00e809d004a02ac010874b00de01cc3b6831f0952005c04489cd13760c3448a40cf813a0094010874b0006014402680730cfe1a1c3b695b5002e0be4044409d813a033c010801d00da000c28d806f00a6014403980750a5626ec8f886bf2b6a24540cd830d0d4a0d6436e85c509fa2204326952a819f0274001806f00ea1d2435b852a8157141c0c589bf0b86266a04ec021003a) (q (ReplayFast.packedGroup 6 0x4940aa913480c3057c6a9813f18d9017e6a9805f03ce018408d959e80c3017c60181e70731017e826806100be45e2030c5790349009e89a827f004e42b202fc5ff22fd012620a8016807f039c74880f522e645fc2fa802d89fe4602013d13504f20a1c8668c412305005624384852306048c8bc4011887a527a003c6b508a6553497384a909da4adc082849b00a2166c2aa4003802232440018d49005a01840248cd3000e31540cc80651979001e0018d491922004401680071952044402f8047004e184c308860f0f9600543d2808f104631c427d80628007004401f8c7101fe02846a1807118aa001c6548c910222017c0018d410926011c30986110c1e13fc6a6856508ca2094414882b0ee21f6c3dd8091111e304c65e81ad03a2334c0da8d3f02ce0b3417880512fd2341201fc0a11a8601c462a800719523244088805f0022000c6a080470c26184430780e5011e1ddc3b887db104a00fc033845f0092353c0348cd304ba059c084890b1a0902860388c55002213dc6a6800719523244088805f0022011c27d8c7101ca023c0e7803e80e3000c6a0956d0021019e308860f08fa117a016c011000e00b4654405f806e3242016c55f0ac2353427b8d42802300446698d450c02352a008cc91005a35246a580071952017c65e81151a8a011c01386130c2200dc09280150f4a025c63880110be63532008c0112bed01960038ca9008e009c3098115006e184400a809718e204943d288230c1e564c6a6850b00c711946a1405f80be00b46a480031a82352c0038ca9192204440b384951a8a011c01386130c1e03c442d812518e21e9407d89610fa60144166827304b61e2468284871216353a02fc19918a900b60168d44807f184c3089848805b17f46a54003800635243068611005a24ba001c02d0c221834221805f1a8a12640318cd302ce042402882731922120c23b803f1a9e350c3ea800306761f24696806519e9018e02f8d4500c2012600380491951018664880072b0e32a202fc02d0c221834228405b850e589a024c1b7037631c427f8d4c807f183c240847f090611dc6a48d451a9e350c0b38109112a0cec682827519e900b640487af000e32a43e58c908023001c65480470c2618440f081eb197a31c408a80970edd001e0038d490022341402d8161005a350401f827304f609dc6a78d1300c201c40838d450c06334a01fcc91006e00b46a0805b02c200446828049000e352401386130c22183c12e87dd0fb620ac02f829300c6344c01f8d45090a1e14071848b08be350a01fc493021600fa031c05b00be0a4c309860f0022341412e87d3192200dc0168d4106da34fc02480071a92009cb358d45092628d420c8cd280bf184c30780111a0a09743ea87c9005a350402d8161000e35243068cf5047a017c24284891a8a353c038829b1a26018c15d8c5480bf184c30780111a0a0974306805b0fba214c3ed8c91006e00b46a081610092009c3c280e3032619746a7402d9922001c6a4848100b60db469f80111a0a009c309860f005a207c40487db0f5e097412f8277059a0b546898c7101fa6154033405b802234140038d490c26183c696827904ba1f5440c805f00b6350202fcd2d0022341413c86130c1e09743ea87c91922019467a93eb000e35243ee885300be2b246a740658c2618341a3823e80b71844306892e80230ddc69f836f1a5a0dd40038d4900b621c40088d4100be353c1478497082a105c6898cd302be041c028405f8c1e183414384890cb90046003836f27d632446968d490c2218342408443103e20243e787af0022570c67a405b992234b461f860d0f4e1f240088cf5044a2adc029853919223524a4d8cbd2bda02840d5402d8c2218342214007987e017c66980070a960da4621802d1a59001e0328d2d1a82001c02f8cd3187e016a003c05f19a6058c6a580651a5a001c13982831a2605343008d44800f15d408e96c300ca1c0402f8cd3192200dc0b180270c22183405b8443103220243d780a52d1232f400381ef0f06039c63840b78c2611fc24184771a8a353c6a18071086a13ec689864118e234140f882cf04b232f2032c7151aa1017ea068c3f00ca353c0918d13016e202402f8d410a960da46218d2d082a34fa05bc0651a9e324461f860d0f5e1f440a18cbd2bda15d405b8d4115920da467a80111a5902de08c81db29a2350caf685570c22183c02f84772b5901960878c91016e350402f881710121ebc0a18823197a0194af64143804e527a05bcc3f0c26183c2a583691a5a0a1c12e80b71a09043e6488027187e18343ea87dd0f4e1f2440c882b00be35042a583691a5a004467a8ac91a9e0194af68067a93e32f2032c6110c1e155c2bd8d4308fa118202fc6110c1a110c222845108ea12ecb2c8d4480b7310c016c4171a7d009e0138cd302a63242013c0271a92055c6484027804e32a40a58c90804f017c03286130c1e009c0d681db03ca078c65e8d3f18e2025c0168d0504ba1e84ae2402780b6015403286130c22183c0138c7100ce043c08c8cbd1922025c0aa87711a5a1f541b7825d1a09019e03380650c261844307953529a2155c6a1846110521f6c12e8142804f019c03286110c1e03ec013953529a2155c6a1846110521f6c26781439a0a00b61b78d2d02aa3242013c06700ca052430986110c1e) (ReplayFast.packedGroup 6 0x49f40d381570a862ab20abc3e9067e47d42e881570eaa47343868c0a80d3073c19183d1060201a41f382150e0501a60e78301062e06ec0348c37155a07641c193850e36150c9744069839e06ec12c822d00d24b8c5fc86850b7a24ac6114259952616b4558422d862e08b428f8bf901920342116d2cd2359073e0dd83d1039e1a94186841b26e22ebc5ea851f098a1afc36e8a85110247544d8822c839f4dc45e841bb837654c40e7824517661dac12c42458ed6091212cc14b05d60c0c10d41cf8ed60f440e741bb8ed60cfc1cb81bb096228ca122c897083506ee15183970ed64dc432283e308062014427824317ee1dac19f87eb2cfe5db4605936d0375090e3b5846f061a4b3400b4145828a4e9c068424184724c643f293f7119607be32781ee847f0cdc04e82b708da470211ec32307ea0e82065c729008614ec0c48185019602f2116c0c9177508960648e68844720843ec42218c1a22d444988148407150c5af41f181a22eda0f7d059004507ae1208ae283d30f141ed41e78b9616f47ce930883cb0f44186842a83c7225c48c801683c30f140b881db87ce17920ecc3e92a2507465c18bb317ee12fc57d41cf87ba00620e3c3e907da008a0ddcaa502af055c5c841b9aa7e548438d41b7862e02a400b41b5804606ce18b8202835f2e8c2a18b34834b16b400580d082c30fa40b040038c1a000c1e88b9c83330fa432f40bf865a150c63c91c104de02fc1dd419387de29920b2cb710016322a0b0c3ef14dd057e35283c306b9056e3b58b9882af036c5e283e7299a472440582f5183d05562258153820e313c2b982b1006100de01b854e82970bac011414799262c420a2c5bd09421afc1a240e58d6e03920a1cff11fde1b5c7ec413f8ffe541457b41278d161a5a091c6d300bd04860048718823b0fbc347411b87de003208cc16b139d04460008b70821f0f040ce83b8821b06cc093406180c20c7c8e082ad05620ce452040438086576a083c3372f2d04169d295a50241040633f88d281ff5ea4850834b226103f6241824281f70d1c15d8adc81e72aec2e68a9e81d303cc18a8abc81cf039c07485d70bb22c02074cb150baa2c2a073ca5d14a6174c52840e58952131a071c4390a364ada06cc651068502de3558244814b5cdc05a82c880df01bc60d40a38e1a14bc9cf88a10e7a19a43359390814304b406281d881030c5c040409787c22e1400c40918b7a056a047c3c5063901d6172836280e30fbc1104069878e2042033c3c92a0d018e25484dc80c3101406c405f98be028a02ec72f067900e60d7803880a31ca41a4404987f22292022c717093900fe02280e8806f16642cd8050805b0eb40d840298df21c0429c8c0f06f5009e29c83ba80330064013803f2099009e00a917900be3e84013895b0ac245ac014850b1d2100a600a917900be3e84013856122d6256c00c80eb09ee45ca013c01900be3e8401380291d2203940e180671bf100a600c801522f200a40cc8df922fe03c48b984ff0be24602014c027002a017c7d08fed038e00a48c0402780be01c47d04019802a300c00c805f002a45e47d0803722d615847488f0d005a043402e81090222052c0238789004e4594a4989a6806f006400a805f1f423c3427b895b2d9e32e2016c019002a45e4786805f1f42163c23d916b197213dcb674019802a45e400c8062804f124c013402989fe300a013c273004e0594028401989fe300c00ac015230200a48b985f322fd0056014917300be3e8478681110296005400c802d12c206647488df910b645fa016c019002a00a48b9805f1f423c34088814b006e413402481ad00ba06e4b319163002e142c092916b0f561a2413b8283219a0dac89a401980be3e847868fed005a0064826402d9fda0054014917302ce012402f8fa11e1a04440a58047035a070c0e28e9122c6560c2cf89b71bf2142c00b913501e245ac1418d58803306bcac34015859a005400c802c80933c3402f95871f41006600c805f1f423c34088814b2c0e3a4402481ad03c23fb43298d2e80933c3402f8fa109f257d400b8101061210446fc402da09a3c3402f87ed1f410066014917301ea00648264015805a0064014805f1f423c34088814b008e00543c44019805245cc07180eb2bea07ac74840158b3216540b3917308f20054243847f22d6460c8b28509248e142c38b866308e2190417c807529760062016c02922e601848264029805a0694a7f917f005a3fb402f8fa11e1a052c024916303d207b47489181012e168401497d122d6155c0474049835a1264084816700a2016402f8fa11e1a44d4a17933f05220122016c02d00d2155c02f8fa11e1a579c65c402d80d2155c786805f1f4232e4826805f1f4201740dd802c80d301a404881090459024627f805f1f423c3402e958680e332e47864069a302017c7d0807122d61594034407180e2023e24c81670212088c0284071a2fe17d48264069a3023c3402f8fa1197206b49b7927909e9019e0cc8fec80c318048bf405f80c2413402f91810bea45fa032c30f061a1152030c06122f2017c031d1810be245fa030d17f00c2051402f91810be653fc8b9406182be017caf68061028e078c78687672302018c08080b30b6e50341c886e70e360a5499f40639fda3a440d68df901ca08740898e910166515c3ce83910f52))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c91c979110ea4eb404c80cd0f3a1e6c3eb8013094d018618686bf00b75f3c05540358016016c15c86590cb61afc928829f127a0fb4186872300c2068401a88b7116a22cc45d80b50fca48e4bc8883f23fa1dfcb3c8875275a5c8c075809901aa045c60d852d017208c411993e304ba2e2c3e987d70b9a1c343ba879d0716033205cc547015747c40684035853e0fb435f9255277602ac01a40b58d7e24f41f6830d116e22cc45d87e5247247f43bf972301aa311c08b406180b60ae432793f900c102ae1e3947b0bf627fa030c2cd00b60ae4327800b062e0a7c1f6830d00c201e492a86ef0e1a3364365922727ae4f8c9a9880316da21ac1cf407987da1a9445b86cb060901861f686a500c222dc182867f0765018602d82b90c9e0b343a5800b062e0fb418693bb0b8a3364b9d8267244e0b2c13693e326a61b9c0558195096601e202dc74b001624f41f686a50d7e2214441888110421f848ea87e92b4e59e492a93bb10ea1b8c38685c504a600d409e8cd90c9e188c11893e30dce16d45b64035822e047405c400b805e002c18686a50d7e016c0a8898311061de407680352a6601843719637253e064c1a1405b805e1d2c32780b500b503b601780e58e9602d6166821280b700bc3a58213005e002c3a5905900b600d41ea876d00310186a42811080b700bc35f884907d20a8cad383c728f6287c618927d0fbe220407c403597a658dc5ae402f80160c3435286bf005e0fa415182d902a2569c2d683c728f6546c213842311020254076815924a200d48f880b513a61cca017c001001600bc02d975b0b6a4a7c18b8c1b0a5a01841e88a771722147c10a81e680c31084005830d0e9643bc62385ee80b700bc18686bf16e20f4426297cf150a220443291d513622eecbc58bc5094216f40de402f801647c45bf80d1175e0f4415a84c51525002e107805b07860c3435286bf03b2002c16c81512b4e16b4a3d951b006a193c4408423084e025482c9251029e03d40ac80b5090e1e4c64b9489005e28542fd886c8017039400581d9080a03c41ee8729041e016c1e1830d0d4a1afc5b880c900c22eec92a85cd116e01a44de80250fca1d041c1851b0a3e5ae40838c4f175e02c40df41d981e2039400583dd035a083c02d83c3061a1a943a5816503b226944d48023044a2eec38689b10b9a5dbc1a18ae9142e009445b88b5070e0e1410c85212c4e180c91c883f0eea18e49d682fd0ad9089600583dd01e21d2c0b281d90046083c1e1830d0d7e5e2c5e285c928ba26f445b838310ca1bd43a841d9861a05440ec81a50c9e0e0c3a840e58e96084c07883e101ca0f0c1579289098a2aba107c0f101ca0fbc1f6820f07c22abc91f8b5c841f0fb41f480f100b60f0c18686a500160f745b8802300c201a43a080c9177626c42e688b7004a1f9428d851f2d722b645d740f187be083c072805b07860c3435f874b01e22f4c0a8947b0c9e108c1c1958c841f03941f483d917a503c607882b501ca1afc10792530e1a0f7c606420f91761dfc45991fd116e21943f280e507be0f6450f80d517a503c619680e500b60f0c35f800b155e287c1ec8bd323ea569ca3d8c210fbe220463580d5163e3032072c05b07860c3435286bf10c60394107833f01e202b4a998559090e0a04112950d24fe320c32e815910a61fec1c440f18786016c107833f01ca218c078822587c60fbc2658a8481e31b94371830d0d4a1afc3919253068622dc45d87e510ca21cc3bf96b90d22494404a84bd0846109c07882810f2d083e1e184c50e621d2c10782138eda106a107c3c301ca1cc435f83e1283e26740c580b923962a92072c731000206341f0405b81ca0bbc14f829d0426083c944805b14c9084e072829d2512016c557420f853a4a241ec83c300b629dc1d588a1283e26748ea818b01721084957405b81ca0bbc1f780e505420a9414f867b07860c3435286bf07b208945ae8b2f12aa256464180ad2a6654349a1820f0426016a112c6bf07de089492988b710ca1a9418688bb0efe108c0a784270426083c1a19251090e1f9433e88b30ef249c4437941f133a05ac0c58259179e1e0c3c287f907120eac61085d70b5e16ec29b877084b330c4a428b9a844b1b8c385941f133a062c6188c1d0bae187a072c00b053e0a8c14e830d0d4a1afc1ee802301ca494444091d500c226c40128bbb2f160892072c7290a3e03945d740618e161c3408b80611775002e1e1874b07ba036c2628a8500160962116c22d23ca2f52116c3970646073c10191dd1561080e413932305e9073e18686a50d6e06ec1e88729000e308c101863704ce487406b81cf045a146c25792b7086608fc0cf885f04b72adc2a588e6845b09c41ab971b16bd080e0dd86a5061a0a8c61183230e4e12ec1e8814118661af4101851b0a52149c13886dd00b22d7c441888b23fa1f843a7877d104e100c1d296b90b4616943048ab10cc2105c06f8e80840712a41518323061a1a9435b83d1086602c416387df2392209cad48ab116be032495185031639073e441888123fa1004ad482031561054e35b872909521b4c0e781530d360b5c02c415f85460c34ad486c102be200a0e7c5290da601640a94069867e01a4258874480d34dc4034408d8d7a590c0464069839e06ec1e88069002e0c341818c3716b60fa43fe92db1176) (ReplayFast.packedGroup 6 0x2712023c04b008e15ba02fc3252d45016e18b88e680af225c56540458ed612fc0dd402d82c631b2007d2ad005a3a342da91cd001e14c45b68ad114de2de42e7870d16f22dd418686a5098a00941e191f10495010e0008aec805b14c401692ad1d1a16d48e6800f01562b545258ae10bb21c3410a875511721df4021816b15ba226419084e7078647c4a7a8ad30b1a147c305402da55a3a342da91cd001e00b40d2800105460f1c0558a7d193e20348fe80890a9100b6007802d0a622e9a016c00f1d1a00b42e885311d1a003c8e6802d07ce0a8c5c6870d0eaa22cc8fe981306422262016c53114f1003e0228e8d0b6a473402d800f15122aec0798a9f14b20efc467400f80b63a34065805b239a16d47468045005a0f141f3800f00ae2c9c58385d10e1a1d54459804323fa05ac11e4057867e58b4128820d07ce0c8c1e282a33026200c96d91c926321f9445d880b016a07a421382392ad20b7c3ff8af707060e141c3830b0c9e120c14580fd0e3e57dc731402d867e2bb45ef89b9136a2efc0c88bd107a20efc10a870d0eaa22dc45c88bb26321df43bf850f0ffe1094213864f050a120c1c1838706161c7c035858d1076181c30584c30a49003e02d91cd0b6a011425983c506460f9c00783a90d6e00b4151981310064b6c98c87e5117604fc05a402d8d6e016c02284b30e520334369805f0b0a022c0c2802c801f003c02d91cd0b6a3a34022833f097601cc06c86d318b602e43a0905502fa1c54227824f042a015c02140d987ce0c8c1e2840d13ae0e7c40192db26321f9445d80b5019a21a43ff8af70992415a066cb271596174410240b9801e316c3a081aa80e70f9c19183c5067e0a74094839f10064b6c98c87e5117602d40398b27160e1744a0d40b5878a055c61b4073878a21a43ff8af704721324807400f80b647342da8e8d008a0cfc98a92e326e21d1c1d4867f0d0e0f0c039816b0336067400781b9016a085452c8869155902d605a8a59155a08e480940b5867e0f9ca1091c9101602d46e381e90dfa3b4407d9012816b2c9c25f8c36801f4dc419f8aed151206445e882150472421c1fb800f0352404cae1881c80e7016c7468042808b4ab474691cd008a01cc05a8a5d05460c8c1e28043019605ac1b08ab080e73a348e6804500e602d419183c5067e1ca41f3821504062c2c2e7853b0086032c0b580db0742076c40291c907061f1c405889903ae07542138229018a04b41808057017204041b88c7e817322647468043031216d43a183b318b653d40cd823f0e222c8c3288354816b0c8c1e286bf034a02e42e880b481730c8c1e28a510b9a02244814073808a473474685b5255a01cc0d280b9078a1bf45288a490b9a081205cc323078a0b9411785cd016b139c044c16b008501ce18b96bb081a5d0c1e280732a265334151838310061f943488231152101ce52e8acf042a0d6a02dc76b2ed901168e68e8d0b6a011418b8023060e016c00b80730ed62bc2039c5b51d1a4734022805b07a21a942da8023060e0c5c00b80730ed62a34206821121c901ce2da8023060e0c5c00b876b151a10341088215204249340cf851b0a3e23ac0f8405b80461b041838317067e1d2c1f6840d002e016c1e8801321ca040c53388b72895016e360830715ca29342e689b1042a22dc3ae88650786016a022c0450e9601ca022c5b5008a2bc43b585e126e5011618683d10da6473474685b5067e12cc12280b5151a203c10a8c9f03ca0f8c1c18107008a0224b1f824f17aa08e49a992e12011011639493710e3a1c6c2ad8044811316d474683d1048a473454684b30da602d44078c9f07c608540f28383020e022439487410d36022c02f85b1156e08fc08b96c701962f5205ac86526320f442da833f048a02e408b838d04822f52039c6d3239a3a3425980730d4a0c341e885b5098a2a042e6870d004a146c28f80d10d6e47c405a88ea80e71b4c8e68e8d0b6a29341f780cd022e01cc32880cb01b501ce31d845700e62262066c33f20b2193c0668ae5071a17344d880db03ea238445b87090a36147c98c952d03d5033618686a505720d0c440870d23aa047454040b98b6a2bc41868a2f0d7a2f5492897cf0d6658fc28d81f1031e02d60ce808a80e71c044d691c1096616e419b8073086e10e42d985c5031205ac19c91cd0b6a02d445b88b310ca47f405c942115da045c0d8844d01a2260406d40b98e0226b425985b30b8a16e405a88b323fa22dc98c816b1d1a16d41e887ff26f602e40658bd081731c044d68e8d019600ba05ac4692776069a055c16114fa0f9c5bc40798e16036201ac00b07860f7401a80990046150c03c4099861a1a9435f82a305b205442d6947b2a365a7c04a865b0846501c21340798786131418686a520b2193c0a883430e1a4a4c540403587ba0f0c262800b061a1a941f4802307be150c53790590c9e260ca8093f68027002c3a582cd083600d43b6809907ba0f0c05582cd098a24f41f686a500f24eec2e480b5249a5b8c28f8523101e2194009865b057102d618b830d041a1d2c9dd85c50bea0d6487c8595081a3a3473440ab853e0fb435f95a728f622044ff925100f2118a04cc2cd08361d2c3b68741001624f41f680ab022e16b404c40ab859a106c3a594488133002c0a8969f02ba0f7c1234035806a0392009c29f0d7e)) (q (ReplayFast.packedGroup 6 0x21ec5d340898aae027404d876b09aa4db42de808907860f744288add16ea4b6c052c2a32595016e012805b0b7a029404e809b95a6090c5c1405b804a026c9b6929910aa016a04dc557013602962988b8680b7155c02d809b813602761ef84d481371dacba98089801246ca02dc0250b8e14c45c397c9174d00de2008490806b001cb768003006a54c45cf4035806a07d4b7686b700061ca4a9891e516f2016c32786511746022466c805100ca094c115852901365d2c59a8123006d026e44087e90a1a5cfa032c6b7095e47940324089a3ca1adc28d84af00cb3364028822b05ae0adc01bc05304ca00da02dd6ed000654c457091e516f20a8c18691f107861adc2ab87290136146c0328089095e1ba421992b70406067c224924714fa02742a184f100b5026eb76800315c247945bc82a3061a1adc25d80250b8e0d5c44188810fc21fa420084a92d7229f405895f109d613b416e852708922cd4202815281131adc00787290a3612bc2548433256e2c740cf8449062e027412d406595c21adc28d8433256e02c421c82c7265a188201ad6ed000654c45d34025801e009401a96ed00ca54c45cc4065801e479498a876b18562c546118bcd2d8e0b7c462809b184d00d6012800f006a01943b58c2b162a2fd461181f52d8e309c0448885110620843f093f72cf2026e327905916b10226613851f061a284cba5864f2e7a3362039c7e510ca4d5433a97ce80cb00d4007876b007330ac0008b98806b003c01a8897036d00d6012800f2fda2e640078c2317ea2c5419f82391856147c1868017259a4bac85c40258d66009401a803925c61dac191833f0d66003c3948b1517ea30ac15e820316b22aac02fc405008f048c070924f0c6a5a94389844d189e00c201cc3970c3a003c8f893150ed62c540e78c2a806b1acc00793712d0e056a012c02505a2003c5e68bad0ed60bac0db4025801e4c54168876b1799000e00180250aae0b44003805f01a1009600180250aae1c342e683e90eaa22cc938852f2612001c068402580061acc1d983c3004a000c38685cd07d21d5445991fd006a1ff40078b11116e21942ab86b3000e0344a85864f249e570c20186752f9e0c44419867b0a3e13444918921284222ec3bf8957158e2f84587865505fe019201ac00f00e62e52012c979000500768ff98128007007438685cd0aae003c01a83dd23ca034401c80b5004a2b745ca8003094221e4bad8b30804b1c342e6800f1362147c459802524e20c349b68ad680730f74a064035803a1c342e68047006a26c4bbf8755258e00e401140358aae003c4599271006a5bb4068936d00022f2201ac8b324e222dc43285cd0aae003c5688b6f16e214bc98480d123e22dd400995290069011e00e870d0b9a155c1f48755116649c4044852f26120344b7691f10786026c8fa80470d7e1b0c3638a791742150c598409b8e96036c0b28b9c808f0fa438685cd0eaa22cc8fe92710a5e19bc39188b5116e21bc43291f501364c0c05583a3016a1bc42d184a302ea0ca4195883f11761dfc5c48047261222e43be87e52632029406a82c508b21dc440b88250f6604cc959856f0b1e1864b1a845e814b128c2978047130e2b7422c87712dee1e3c3d980a5026608dc18c92b2816b07d4be58adc815719ec1ce409b87d21c3437482ab0d720e7cb3780db15ba292c55f829d2e822b6c934943700f10226039800f0a622e52039c557001e00040d28ad6803b1c342e68723001e0cfc00e8397078a0c8c1f481dd2a4a34f43aa966f10ca202c45991fd07421ff420180db058a19d404d82a90e1231644b9852f0a66248c3b887730f7e2c440bc82150dfa07a4188830f070e1e0c025c5210cb21b6200ec5cd003a017c1ee83b30d0e1a74025852f2612213c64782d280970f743a58557001e01cc58883d12eb602a402540738e1a1734007851f004a5d6c054405f8e1a1734007805f15ce1ac45e4851f061a009202fc5cd0a5e128498485bd2ce2213c9c882d30d86071c01cc1170a860efa00ec55701a201cc29786b70e1a173439191e50766022c384860d003a017c0448039108222dc3c6856b00425dfc3aa8321025a008c1f194188073022c57687090d6e0cfc38687230e524c643f2850f2cf2193c0119059004208841908ab70952048c36980390d3502261e186b70b9a07d435f97ab191a22dc22b931910ca022408b80ab2382008a055c31b0eb902263848071803e038cb1a405f81161adc1d983c30b9a16342fe85ff00be281c45b931910ca01c40fa875d003e1b64644802280e32bb43ff84390aa9017e35b874b0e521afc36186c7034e008c60380510246027455b8039855a014a00ec55701a201cc29791e501161adc1d9833f0e1a17343a5939f10c2007401c86bf0d861b1c28781ef034d00e62e6870d0a5e0224023939f10aa0134430874b0e46281c9c88887116a19ac24f84a3094a00e403886d518b20c9c02f408b81b600bc5e840398b1a1adc2ab800f0a36180c275819f1d9a0a2408981250bde1e940d69338803b0224297870d0b9a2bac00e87f70a36159c2b5845701164e4444384a5022a05dc3df87b50071022e35f86c71512008c06f80c0811320f441f9271116a21f43398a0680e71adc00791e507662b9c5e28bc900265b1c01ac035022d01ae1ee87490d0e012e00792452c6e) (q (ReplayFast.packedGroup 6 0x2e1209ec00305c104d600181d28267000c936412980064d9a092c00311f5045600188f68227000c51c411180062d5a081c003166504060018aa081ff000c53540fd80062f0207dc00316ed03e60018aa881eb000c5e540f380062e92078c003157903be0018a8a81db000c55a40eb80062ae2072c003182d038e0018c3481bf000c5b240d9800630f2068c00316510336001893e8197000c49d40c180062f7205cc003185902d60018c288163000c61c40af800628f2055c00307c1029e0018ba8814b000c53d409d80062e5a04dc00315bd02660018bfe812f000c54b409180062ed2046c0031599022e0018b128113000c58440818006296a039c00315dd01c60018b2080d7000c592406980062aba032c00317a50186142805f81de4c3a02dc5f909f6271a02bd2ad00a7000c3b64051a2c245742fe915e808b03fc1264037866a0fe41bd403580020072017c70707da0fc200ec003012d003e10a89c88017000c3b68080800700743f5800300162c1c001800b003a00240178a51042a003c580876b072a325444b93e507060ff40da81e115a900be00e800300165dd45728b0700121dac179931527ca2b1411a82bd15a900760058003001e00740978b01160e00bc8f880d10b7a04d40488a5107d25dd4572402f800604bc00583dd15ca00741f4853115aa2c1c35f800f16021d5c45991fd080619b414e83c3161a0c8c481817302ea0774432886f2632024411a88b523ea29441028ac50e46101496a8b050e1600bc06d870918b21944934853509b6188a017c45312ce3184083401d8016000c0978b0a8017000c005801d005e00040978c18805f000c005801d025e00bc0078c09171e306401a91f1000e08b416f88c52d8e2d4c3279059182900d660c830d0646080c55186a505461c9c11a84a1057a02345a98543182900be007812f18122f0c1ee91e5183208d4000830d0b7a147c5c783d1259d0076001801d0fd61dac98a929104862efa00ec003013a04bc3b5864507c64c5412180451719003615183c707d2247c00686f30039002e298800b00061d2c007812f171a30141d783d1005e2efc1ee977523ca17bc1d485bd22f500be1e8874b033208148fa81a716a2150c54f400b8016000c000802f006a00dc023c12f150100de1688c4700265d6c53140358d7e131408e83c307a222dc8f8886524a20184623824a8017000c0009775001600bc9058b6c805f00d41e383e9013200ba01ac2a30d7e0f1cad381510fbe193c01a400b8d7e0f4401b82a32b4e0fa40a8969f0fbe193c01a800a806f5dd4007920b177200dc0a280130a86008a01bc00f17720c3435281170e165b1c217808b000e08d201ac209249d009618682a30119007e1e385cb006d000e01a8003004a015c023805126da2c0c4268865003e036c61b851f061a4944ba58a130d7a2d7c32790591865007e001802500a24db494c8855109a219402b8b030b7a12ec01a85c700a62c9c513801f2e964a540388b2280a70094392936d0a5e21343f2804707a259e4029805b2eb62d9a029c3d1061a01ca028c003006a015c023855700a22fe457f83a907a20c34b638bfd00a601ac5db405385be2314b8d8b4c80a3000c01a8057008e0cfc012852f0e4a1ca435b91e523e20f0c02d81f500d21c2402f8af12d8e045c03280230246014411f8053156d01968f28af12d8e045c99796790c9e1f9c032888d1251014e394812304d6014a034c22d01b5017e01a800300ae011c01287250a5e47948f883c300b607d402f80690d6e1ca4028829d01120294b5d40898d6e1ca402886cb0112200c04d8acf014b048c156823f00a62ada04dc3e50aa50226ad492cb00e312d456740698006009401a8057008e47c4392852f23ca0f0c02d83230b8e08b418682390546080c47488c513821f8c3ef864f07060e1c41087f3107e472438f87ff06a60e942c69587022653242b4405f86461adc29787250e52050402f8b2318660c3416f88e92d3e27045b187e307c60e0c11181070246014a02fc6b70e1e5ba43c5888510c2017cb63822c80bf01c406d405b964e2f7c61b832305be0a8c462860d0e122d9c327905918761c3cb74878b0fc620043f89355299a10542744047800e011c02d85570752017c1688bb680bf58fc57f832304062a64359833f0e52057c02f8b4c80b7187498a91e115fe0f740344047804a12842de8b0326da213402d8b2710a24b6c359833f0e520b445ef92e32b520294a668b6715760f8c023405b8fca20cc19f851f18f6133433a86bb0d7a10e41c68b232e9e0f4410440578ed64dc40018025006a1dac948833f0aae016c044809b26da2134425885126321f943f992db0ed6029c327871b070602ac02b8aec81571c2411c96791182052a053c33f27ee143c02bd5a900ad026e00180250aae00d419f808926da4a6442a805b109a219435485bd0ed6171c122851f2e964a54b3f8a8681131dac98a87470c8a0f741f181d10012029c2378299002d016e0dd80da806b00d4001805b0b1a14c4044809b174e1dac9b882c081370094121830d0d4a026c5c38447042a4db453e884d10ca5f3cba586bd035d022601285c701122b84569876b015e4db42de8add08264a6428f92cd10aa4a54b3f81e28113000404e8b2680b7022402d40a5878e0292044c215004a0224298809b970e) (ReplayFast.packedGroup 6 0x24c012813300c2219407580ff0d825f3c04b86b50fca020430a864f0c6208c4465801b0269024e012813300c2219491c87e501d603fc36080690d3e240436d80ed0c9e5b94129850d01de020443a967907c6132c05240619006009407f80eb008a03bc00095a901490096b7085e7008a03bc075811d012e147cb7085c5080e1a8c08a81250202002409582170bc203e409e852f09424db48f4884d253220cc42a84cd0c0a10e4240802501da09bc1dd8550804b4db4426886509421c9c351860f0d7a009467e809300c25f3a095c0eb0202047404b96e110f6178407c40258e4e1a8c012411d808a03bc08d80a50da203ac395802b010201a418696c7126e5c6c076411b800203aa073c04300de19c206eca63133a2a72069c039255a034a06dc6ad0b860cba050c3d9003100eea0f83f9030e0eec13481fa807300ec0258043042a00e42df85cb00fe01bc42b88b325de18242c6811b0086014c00c851b15e20dcc6aa84128073012c01d8043007202844598779162200041d58ad681430474588406d915a22ec900403b8142012c036872b0086172c2df821500fe02b43bf806f10ae220c9778609008a16342428ae5122614bc0ff804d01222bb43508c5302ba22a445093192532001c2d385a901b619cc251870502b604ec65b803b2e0e1882056c851115a05ea050c06d0096010c62385cb0b7e085403f8aed0d4205646298ced0122228428d87c30d9e179cafe84a902a65ffc1f180a0809704ac527804300964d1400380da8097296406e8a5d00da228494c80e714a216fc43e84a30ce619ec0958a4f000e036c38285c711561df4026957927ba1b3c456877f1152219491c93190e56231c46180430276056c0ae804b196e1dd4b1a86170f32295c327945705ee191c1c183d704a602b436b842305b60f8c1e68a48815b037452e806d2532039c52885bf10fa19cc02180ad04de08ba0aec2190a4618220adc705061e196ca38413b80121c1402197990e3a1c641f183830c9e33cc36c8621061e0c4423f8cb68257039c52880dd14ba01b4091c04308e5039e52c80dd14ba1b3c2f380dd14ba231c46196e12a82292409d8a4c81bb048c06e8a5314a2010c3a580e70b7e028a091c0dd14a601f46238a4c81bb1d2c069c053019f1cb429d874d18360072036d2ad006101461f29776806359fc0678ad70e0e01b4456877f11424724454886f14a6085439580431622119c56386d1080e5b845be803118362adc57380ab06420f9c820839f2c5a600414e82fb09fe0142018c7011622326c013853f0a7a2c04129826f04d200c458782b101ba1c3c35e82fb0c7e0a6422b81fc819f1cac1968cdd071e033c56384070df6034cb7081072492313cacf857d0e3e55641af86290416048c31581f6819f2c44490892302760114573406d8086609c58840438256010c1e983d5019e2b5c2df8add02b62b8458c833102d60f0c0368c1a82b7011402141598b9616fc1a041538bce1452095cb4f0085033e02183c3019d030e1df8bde808704fc1ea83c90085021e1f5802280eb053c0a181b7062e005c03a8153085901fe2df816880f70a9c1f986c70ea501be938877902f5018e5e483231729011600d941f00f6061c13481f88037501402280630eb6006c1fe8335062e1cac042818702fe15e4623806f03f20f5c5b094152bda0ec413682610e3e021c03f834d0a56239a042c3fd03bd01161fe81df07fa04a400d872b02d605fc0c580a90b7e030c42788ab188e0f5ca0a808527860ccc21680450e0e4ff2061c1290b7e55e4623807480c70ff4ad5401b87fa56ac623843b280a1c540c6843b280a1cac19a8ab70e26015c1fe94f10722077c29685c5066a0e0418b816b030e060c10389112a9e0acc1e1819b0aaa491c031801b025202a421685bf13d5006e00d84ff11cd018e18b891911ce018c09e910d1efa44743768eec80ef030c03b4091976604ac7468bad0122482c11a4091809e2edc386809100022dac38386bf0d42174c0ac412b94fe013c5db809100022dac38385d118d204ac30f415998d254ea05cc5bf25de215c93887790981013e5d98001009e59fc53f404f81222daca4288ad0efe013c5d681590c9e04fc10a846700465e3400480b8809f00045be809102b616fc3958b6b18d21c1ca4288a1115622b494c877d0efe59fc53f82150b96119c94a80232dc2179c11a804f10fa19cc01d871f0c9e54cc571403b8a360e0c38983d7084a10ac0e481c50dae00ec6b78f5282b702445be967f2f3229fc1f182150e3a0e0c0008b6b18d25daca424159806660ec01140b980ae1c6201cc039162a02e419f80bd80a6007205cc0b907a6056445488650fca1abc38380bd16b259e45008c23046230ac30a864f183618cc0c6854b0e3e2aac1c19710817b58dc1e183d917322c544ce8c2701721c1ca0f819b055e4a241fc83350e5e02f4ae18c2b061a1af4056851b06f2306c1c08b61072615f46318288817b58dc4ce8c2707b22e6405e8b1518465b1c61540bdad4a507c0c181870179056690380b8820b041427a83b482af32c434a41538e0e54e20a8cbf30b7e02620a1c129043504de1758bb281d3102411d86d701d204dc72281c5007504de0e681c91e7503a611d84090dae04dc0a14003800603a20a7c003091905160018c748283000c0d1413f8006)))) (q (q (ReplayFast.packedGroup 6 0xa4a2083ef00a608542e8806d0efe1094026c38326a10106014880728822e9c5ba804118ca092445080c3016901264038a7900922aec62380290e0e010c54483bf064659cc385887715650126014880714f21774b708045275229a45448051152901062e88ba6806300840148043188e2f2402080310bd630aa020c021188e2f2455383e70a7201344598041128e3374615805324fa355c6129293081901060108c47179200a40218b9500c61c1c05488a12392209c5884031818e228403d80c916a900860358c050052010c06388a7114220fc8ea80311792306c296804518560ebc38680212efe01245aa403180d6019c014804302d601045ca8707064602bc26b8030808301ac1c7804127862f22020c06b0052010c033816b018e22b43bf88ab0efa22848e496f916aa02bc020971d03e61bea057c02918560ebc4e740a9828e00a2033c02900d6010c03380451792031c060877900d600a402180c7114247244068857008101360148837162101060358aa7042a30142e780290086281450483e7084a109c0208bf3000e307c05780d70152013206bc06b00520c2c01c40af8b1e02bc30540a98e5605241c38c6d172a1bec054404d850601343c240af88fe121c30b404d85061fbc3fc834f05460a9c18940418506010c35685c301b6228c026848501ee01043fc80ae818359fc033c029008630ac02983af018e22848ea91c900ce03045e440c780524d1468a8c1f000e2fca060d41f036d01ae29d806b2db205ac7468a9f0052062c5df8201255a3062035ce8d255a03040358bdf0a761cb406b8c37018e1d345d340c78052010c9a288a123922aec1f380c72841035e55d83e70052010c0038c010d5a32ac5d3870706464e54063c16b0c5d01ae014853b0e5a01ac54484ad0e9a29e2035c0290086176495588b30ef24d14061806b238e001c0b589cf17a1030e01480430a761cb435687390e0e1d34b97811916e901ae01483bf176620dc03540c1831618ba05acb83000e2e72058c0290e72253400393d8815f0a0c1a782a3054e52da04ccc19008a2efa042c0c3283e2d9a041c043005101ae069802880ab0dcc1fc918a802300a49ee870701060154324801100d5020e39c802880ab22848e4929900524f7419187070106135c02a8c1f186e0ef4b3f8aac80ab0a8c45387f311521f94191870704720d4457b83532e6e015462b949e810722848e4929900522c4459383bd2cfe2962008c8a100524f743838c65010600445888a592a72032458340838052307c55695390192302a008c0290e0e0c8c26b82a3114e1fcc454886f0fca08e41a88af706a601545048bcf0022319c06b8cec80d700a44b18acb06a22d6a014c12f005100fea0f8142805300a403580b5007e0604075403f807e173c072406b807e03942e985d501e2036201fc083018200a40b580e5010a02d429780af01b21cacb3f86cf01d60f9c05880f306460f14a1093f5080220143e288610fbe1fc442795430cf6128404c821503ae07540988bbd0d6a01ac07188c50e6a13a43ff9355090600fa058c0af01b2020c01480852cfe1cac08f86cf177a1a740cb80eb016a0304a069329078608c4200806b0fbe0a8c16183010252101c63740af810a02d404180c1005205ac07283e92f8202c2042c0e5255a03643868083018200a40c080eb07ce05ac37f806a810700a4041818b0169020e04180eb008a03641f780e50baa167402985ef231a0fe4005408382fe00a6014972f016900a604180d92cfe020c06c80eb005205c404280c0805303ac10a80e50b8e14bc04180d9008a00a406080f307ce0c8c1e293f5101a109c05780ab1fd102be203812880530e3c04180d919ba03ac10a804501820f9c03589d101be101c0148fc8810703943a585cd00a6020c07580c7016a17bc0579000818f020c3a5862e8107020c74680b481071d2c06380e50e1a17340418755116a20fc029852f021210144bf801c818f507c00540b1a77a01aa057c10d01ca14bc041870d022602bc0b8816f02da0304a0f80df00d604a436398150ef622dc45d825324721dfc96c81c3018e15bc959845708f6102c058825508b6095c3b7838b0ee9043604180e50e1a20f441f9271116a11a4c0a87590162037c339941f0a86550c060817101d504263a5800a81071d2c1f48082820b0cb43a6838f0a5a24d41be40f1acfe03aa067c74b00860182059c3351131024e2ab96390c79020e059941f018101d6484857902190166171814d088100b63328c2b0b962aea00ac0150212126402c40158b2a03c438a802d002a1c5c049838f01061b2c323836700e9020eafb84350a22033c478402d8e2a024cbcc40158e2a024c2c185950e2a059c07892df012600540cf821f2bee020c0cd8127083e00b4aed8104802b0e3c38a80152c6e04fa078c7150e2e4b2410e8058816703641f680de8127024c38b836b19b1024e04989b707c6059c2c6820d0e2a00542ca811524f2047410f80b303360a5c14685b7086a005cb3097bb01e10476041810906ca144434a9364822b1c5404980150b2a0db40cf89b702ce07b40cd94fd02ae107c1b2976d16fa089c27882bf152a054428040f1828602a40a785c90b7e1a0a049c38f0e2a0f0c1b2813f0b2a500cb1b8075913201d202bc057023e5e82030c01b01e1009602180188037) (q (ReplayFast.packedGroup 6 0x3364001871f003a0e4401384ab0396483c9e4811c804f000c02b89b7004e02ea017d5ab06d62df438f40298d7e507c1fc899d066a024c15c8070800b0014029401d804e0074c314027804e000c00ec00f003a00a2013c00f003a06b4013807680530fec01a402787f200d200ec7150e26003cbff9731003a014cb3f8045080e000cc31813f01560b9402d861a80373a2425b801a803b014cb3f98630006011439595ab003a027c02b803c803b042c203944e803754dc7a3401596fa1c72008c01d061a106c00b91bf07f20cd4a0f923f0306066c0018011052e5acc0e0890900ea15f42a74011800646fc0088379020e098c17482e72b6a07042c081fc80230dfc1738908800f014c01a4003801e001c6238007008a014c0038c1b066a226402280030e5e156c008837300760c3401b801b0b36005400b839100b1000e00380450e5e000c350804d00861afc19a8c9b0052609c63988a114e64754013889909e9009e001802f004d00a600180070e5e0cd464d804d00861c1c5398899006220c2013d2c70cee0372003c0030d420134003804314de1c1c0138a8d0d7e31cc0234027800e009c01196e10022001c013814b0122000c0268a6f290a228494c88a90fca1c1c021830d0bc2179c5418a810b7e21f433d86730d224d54a9982312e422a12013c003009a001c5379485115221943f286a1008600cc36083070c9e5f3c0488011140208e4118971f1509006e62585ee800f0044026800700270e5c05e4007801e00041cb8003006a2df418680430156004c87690eb0be243bc3af92c5000d004e8df829925be0e9a003c0030b7e04f44718a75000e52141a88aa48007000c08d83970156004ca0680a48027000c1cb833f0282006400d80528007000c077400daee6002a001c0b3001e000c030800d012e02042d68026801b0184001800d07d2009a006c081000600340094027988e03ba009c01b00150036186812500c24a4c076802924fa01a445b88b311761ad43f2886523fa1dfc21480d501dd000e00d800b00c203e4080801b0026003404b8003004e03bc024800e804f003ca0f816b117900360408013020203e4030800d094210c4077939107c60fb460d86c3004e03fc13780ec802704f4009800700d1004e02580ef00221874030810101f2013c076899d01fe004c007404f8fea22dc4329529001d012e08080610e1a006c00183e90eaa22cc8fe804b014a0136000800e809701843fe80108093018435f81010e1a5eac2979391273e22d43358881000210fc05288bf00d101060078129061a034a018c5bf14e900b6021807e80531a7c03c400d8b7a0032010c2cd036500460258080801f020c0168011004200a4018804100922f7c395894701322bb40ff804f000e2f4438284b9080e003c0114049969e01060188083005a00440d68021005201041f183eb009a1c1c0288bdf004604dcb708049000e171445585bf042a2f443be86070c12163428d8aed015608e41d390a92c5a54fc1994051802206b41f58031005a01145b380852c6e066c00880210052014c2df936a809b00b40264041806200b4020804d96ea01145d34041806200b4010802900822f7c02985bf00a901060148707009222b43bf88ab0efa00c40418011004201042ab804d0b9608549778425084e18241c3838501ee121402289b513722112026c0290b7e0082024c0830161010602280290e0e020c0088021136a26e45df85bf0b9601bc10a80b903fe203442b8425084e18242c78591070a03dc41c403181060044010807f005100b600880210bae00a41f7940b002200b41f780210bae00a404191f50122001c5e893452fba228408b91d527da4aac235402d806222cc3bc8029004200442eb9257008601040148043268a012402686c7002200842eb81ad0b3a00e45a7802c809300a402180110042175c0d6859d133a0fe4024922f0d8600b401c404d9696001c5ad404997f6001c61740418dc602c2018c335002200842eb81ad00524fb496392ab188e306c02e8b51182224c401d402d80521abca9d80b70e0e02d2008c011005a17ac0088031071e014c9a84031805a004415a80bc805b0044010859d00621714016872b009100c601480210b7e004429c8083015a4b6c01883e301ce2aec1fe8cdd080e0eda018c029004201bc4598021005257f455d807d258e51745448ab3133a29a2008c021005200c454f85c70b7e010454480111576028c1e78a58802300c454f8041151200a401085bf0b8e14bc2ce872b019e11cc056806f152a4b6c41e8007155a1c146fb8c99114219ec94c85a9009a1bbc38786b9073e2acc53483e3017e004453c404d804205cc014852f152a001c55686a70c1a23bc4798927129e29e41908329071e0d7c22c8231244e205cb1d961b020901060188a9f005200842df85c7008a013455d4031acfe00842ce83af005216fc0188c1900fa039c5df83ed02fe2952018c0210052048c010859d075e00a42df80310e0a0104026c043014501066008007186d00c60298021005216fc8f18c010086001c39d801911424a64abc803117be0f640a7959d07fe038485f4031805200848f180430e76229c029852f0e420dcc20285432316069c1cd96e880430084018978b307a0102024c40f2b5501060248c47100e01040288bdf0052014c026808e80a3) (ReplayFast.packedGroup 4 0x54bcc8713003600049568003003a027400f809a803b005439597990e26000c327801b042a1b3c3b485c500024ab402283230406022c1e2800307ce05c420095151016201421387c70602075c0628c7f01562ef47f4401b80060854afe86cf0ed25e6400092ad008a1cac01280f501f603f443d8091003a01cc00d81172d8e019435a8154803b000c10a801d004500960018215008a010c01280232c8e402c2334025808657f436787692f32000495680450e5600e4186801b022e1af4980845d0e0e16fc5b7401b879a603c8df8c6c802b000c956864f07c6101c0228215002a010c00d802316d2591a00dc003002f04e401c4015800608549568001080e005400d801f0136107404640158006085495680010c9e101c00b80150ebe0114367872b01ea008c07d801d081e03f200ec87b012200ac032932f00e5006e0a2811106b6027200bc40700024ab4022800307061c4c18b80ab004a085400b8307028a008c0f081028013011400080ab003a179c004871f004e007400092ad008a1b3c3958391005e1d7c001813f00626004b59801a806300c4019811f18de065a019c00304fa618c6b780e88063000c02090e507ce021a017c01d0bce0482013c01d0e56254c00e85e705d900760228b7d005e49e4ad586cf0e5600741b6871e803b))) (q (ReplayFast.packedGroup 3 0xfc1fc819b0c4d005600480170e96005200bc001000e00243a583c32c6e002a008c001000e00243a5805300165f7c05080108003004c00480d300861d2c00080530021001e004874b000d00260008013001202f40098045002e010c029801101a5005e022805301a2005c008c0110031004e00080132cfe006c00e923f2cfe02f200ec18d0045006e029802080270004b3f8012802f010c05383d101a1005602980188013003c00192ad0002002432780152f321c4c00d8017003a007c04e882d1659007e00f802d013500761f3821506460f1420e8203158e4f4404640178006193c00a97990e26006c95680170c9e) (q (ReplayFast.packedGroup 2 0x2c2ca8089000600140a140038b1a0024386801300061afcb5688b5107e175c959812d0a5e22ec3bf83ef171222cc93888b710ca21bc00383350002004406580cd055e26741fc941f005200dc038810f02d619541c187150cae38042d789bd012a017a005c0150002001c009800300120fbc3a580530016) (ReplayFast.packedGroup 0 0xf0002001c004874b001a005c00880010116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36312 : (runProg 6 (evenMask 217) (s36312,get4 s36312 0) p36312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7396 u64 64),(R u1 Z4 1)⟩,⟨Z751,Z4630,Z751,Z751⟩,⟨Z1594,(R Z5704 u120 120),Z1594,Z1594⟩,⟨(R u48 Z2469 48),(R Z6855 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u68 Z169 68),Z3826,(R Z7484 u110 110),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),Z4970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z6102 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6988 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4120,Z7660,(R u68 Z371 68)⟩,⟨Z1182,(R Z5157 u86 86),Z1182,Z1182⟩,⟨(R u103 Z2013 103),(R Z6398 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2944 121),(R Z7126 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4293,(R Z7767 u64 64),(R u78 Z629 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5358,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2233,Z6719,Z2233,Z2233⟩,⟨Z3341,Z7236,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7425,(R u65 Z25 65)⟩,⟨Z811,Z4688,Z811,Z811⟩,⟨(R u32 Z1623 32),Z5826,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,Z6902,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R Z7518 u110 110),(R u65 Z206 65)⟩,⟨(R u53 Z1030 53),Z5027,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),(R (R Z6166 u64 64) u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7031 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4157 u86 86),(R Z7681 u64 64),(R u65 Z431 65)⟩,⟨Z1235,(R Z5185 u86 86),Z1235,Z1235⟩,⟨(R u48 Z2047 48),(R Z6478 u110 110),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7161 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4390,(R Z7831 u64 64),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1470,(R Z5408 u120 120),Z1470,Z1470⟩,⟨Z2299,Z6750,Z2299,Z2299⟩,⟨Z3388,(R Z7256 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3721,Z7444,(R u68 (R u65 Z65 65) 68)⟩,⟨Z890,(R Z4718 u120 120),Z890,Z890⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2649,Z6926,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3970,Z7567,(R u78 Z269 78)⟩,⟨Z1097,(R Z5059 u86 86),Z1097,Z1097⟩,⟨Z1933,Z6270,Z1933,Z1933⟩,⟨(R u53 Z2810 53),(R Z7071 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z532,(R Z4184 u86 86),(R Z7711 u64 64),Z532⟩,⟨Z1296,(R Z5231 u120 120),Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z6537,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3199,Z7189,Z3199,Z3199⟩⟩,⟨⟨Z715,Z4418,Z715,Z715⟩,⟨Z1499,Z5557,Z1499,Z1499⟩,⟨Z2356,(R Z6789 u110 110),Z2356,Z2356⟩,⟨Z3446,(R Z7291 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,Z7462,(R u4 Z153 4)⟩,⟨(R u91 Z945 91),Z4925,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6948,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z328,Z4090,Z7641,Z328⟩,⟨Z1157,(R Z5087 u86 86),Z1157,Z1157⟩,⟨Z1966,Z6330,Z1966,Z1966⟩,⟨(R Z2885 u64 64),(R (R Z7094 u64 64) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4238 u120 120),(R Z7737 u110 110),(R u68 Z580 68)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5303 u120 120),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨Z3257,(R Z7211 u110 110),Z3257,Z3257⟩⟩,⟨⟨Z735,Z4510,Z735,Z735⟩,⟨(R (R Z1548 u86 86) u96 96),Z5586,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2441 103),Z6827,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3528,(R Z7342 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7401,(R u1 Z11 1)⟩,⟨Z756,(R Z4635 u120 120),Z756,Z756⟩,⟨(R u91 Z1598 91),Z5795,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6871,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R Z7488 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z4975 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z6114 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6992,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4126 u86 86),(R Z7666 u64 64),(R u68 Z378 68)⟩,⟨(R u32 Z1193 32),(R Z5163 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u103 Z2020 103),Z6426,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2955 57),(R (R Z7133 u74 74) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4298 u120 120),(R Z7791 u110 110),(R u78 Z634 78)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5382,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2240 u123 123),(R Z6727 u110 110),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7430 u110 110),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4694 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5833 u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2599,Z6907,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R Z7527 u110 110),(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),Z5034,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6193,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2759 53),(R Z7041 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4166 u86 86),(R Z7686 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1253 57),(R Z5192 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2060 103),(R Z6490 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7170 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4399,(R Z7836 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1474,Z5417,Z1474,Z1474⟩,⟨Z2318,Z6762,Z2318,Z2318⟩,⟨Z3415,Z7263,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,Z7450,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z911 u86 86),(R Z4904 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u106 Z1743 106),Z5970,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,Z6933,Z2662,Z2662⟩⟩,⟨⟨Z295,(R Z4052 u86 86),Z7586,Z295⟩,⟨Z1101,(R Z5067 u86 86),Z1101,Z1101⟩,⟨Z1942,(R Z6290 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R Z7075 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4192,Z7720,Z546⟩,⟨Z1303,Z5250,Z1303,Z1303⟩,⟨(R u121 Z2128 121),Z6549,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7193,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z719,Z4479,Z719,Z719⟩,⟨(R u32 Z1504 32),(R Z5562 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2404 48),Z6794,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,Z7468,(R u4 Z157 4)⟩,⟨(R u91 Z954 91),(R Z4933 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u103 Z1797 103),Z6046,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2721 53),(R Z6970 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4100,Z7646,(R u4 Z340 4)⟩,⟨Z1162,(R Z5109 u86 86),Z1162,Z1162⟩,⟨Z1973,Z6344,Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z7110 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4248,Z7751,(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),Z5312,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2211,(R Z6670 u64 64),Z2211,Z2211⟩,⟨(R Z3263 u123 123),Z7215,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z739,Z4598,Z739,Z739⟩,⟨(R u32 Z1557 32),(R Z5676 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2445 103),Z6832,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3536,Z7353,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7409,(R u1 Z15 1)⟩,⟨(R u48 Z765 48),Z4648,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u32 Z1608 32),(R Z5807 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6886 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,Z7504,(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),Z4994,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z6129 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z7000 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4134 u86 86),(R Z7672 u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1202 32),(R (R Z5168 u86 86) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2025 103),Z6450,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3095 124),(R (R Z7141 u74 74) u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z641,Z4310,(R Z7813 u110 110),Z641⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5391,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u48 Z2249 48),(R Z6734 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7434,(R u65 Z34 65)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u122 122),(R Z6913 u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z228,Z3881,Z7540,Z228⟩,⟨(R u117 Z1065 117),Z5046,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6218 u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2763 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z506,(R Z4170 u86 86),(R Z7693 u110 110),Z506⟩,⟨(R u121 Z1270 121),(R Z5204 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6510,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3158,Z7176,Z3158,Z3158⟩⟩,⟨⟨Z707,Z4403,(R Z7843 u110 110),Z707⟩,⟨Z1481,Z5527,Z1481,Z1481⟩,⟨Z2334,Z6773,Z2334,Z2334⟩,⟨Z3422,(R Z7271 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7454,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z916 u86 86),(R Z4912 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u106 Z1752 106),Z5984,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,Z6937,Z2667,Z2667⟩⟩,⟨⟨(R Z306 u39 39),Z4060,(R Z7626 u64 64),(R Z306 u39 39)⟩,⟨Z1141,(R Z5074 u86 86),Z1141,Z1141⟩,⟨Z1947,Z6306,Z1947,Z1947⟩,⟨(R u117 Z2847 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4220,(R Z7727 u110 110),(R u4 Z555 4)⟩,⟨Z1310,(R Z5281 u120 120),Z1310,Z1310⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6565 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3232 u64 64),Z7199,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,Z4490,Z724,Z724⟩,⟨(R u32 Z1511 32),(R Z5573 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2411 48),(R Z6805 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3496,Z7305,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R Z7475 u110 110),(R u68 Z161 68)⟩,⟨Z966,Z4940,Z966,Z966⟩,⟨(R u103 Z1808 103),Z6061,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2727 53),Z6974,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4106 u120 120),Z7650,(R u4 Z347 4)⟩,⟨Z1172,(R Z5114 u86 86),Z1172,Z1172⟩,⟨(R u103 Z2004 103),Z6354,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2927 57),(R Z7116 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z615,Z4260,Z7756,Z615⟩,⟨(R u91 Z1378 91),Z5334,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2216,(R Z6690 u110 110),Z2216,Z2216⟩,⟨Z3319,Z7227,Z3319,Z3319⟩⟩,⟨⟨Z743,(R Z4608 u120 120),Z743,Z743⟩,⟨Z1567,Z5682,Z1567,Z1567⟩,⟨(R u48 Z2455 48),Z6837,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3563,Z7368,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7414,(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4678 u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 Z1614 32),(R Z5813 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6893 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z188 1),Z3854,Z7510,(R u1 Z188 1)⟩,⟨(R u68 Z1015 68),Z5001,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R (R Z6154 u74 74) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7008 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4142 u86 86),Z7676,(R u65 Z424 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5179 u86 86) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u103 Z2029 103),Z6470,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7150 u74 74),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4375,(R Z7826 u64 64),(R u78 Z680 78)⟩,⟨Z1450,Z5396,Z1450,Z1450⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6744 u74 74) u110 110),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3382,Z7251,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R Z7440 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R Z4713 u120 120),Z882,Z882⟩,⟨Z1712,(R Z5864 u120 120),Z1712,Z1712⟩,⟨Z2623,Z6917,Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3885,(R Z7556 u64 64),(R Z253 u14 14)⟩,⟨Z1087,(R Z5052 u120 120),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6234,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7067 u64 64) u74 74),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4176 u86 86) u120 120),Z7703,(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5226,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6528,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3180 u64 64),Z7185,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z711,(R Z4407 u120 120),(R Z7849 u110 110),Z711⟩,⟨Z1495,Z5551,Z1495,Z1495⟩,⟨(R Z2346 u110 110),Z6784,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3428,(R Z7286 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3760,Z7458,(R u4 Z147 4)⟩,⟨(R Z938 u27 27),(R (R Z4917 u86 86) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1773,Z6002,Z1773,Z1773⟩,⟨Z2678,Z6943,Z2678,Z2678⟩⟩,⟨⟨Z321,Z4085,Z7635,Z321⟩,⟨Z1151,(R Z5082 u86 86),Z1151,Z1151⟩,⟨Z1954,Z6316,Z1954,Z1954⟩,⟨(R Z2880 u64 64),(R Z7089 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4231,(R Z7731 u64 64),(R u4 Z563 4)⟩,⟨Z1325,Z5291,Z1325,Z1325⟩,⟨Z2191,Z6630,Z2191,Z2191⟩,⟨Z3237,Z7204,Z3237,Z3237⟩⟩,⟨⟨Z730,(R Z4498 u120 120),Z730,Z730⟩,⟨(R u78 Z1532 78),Z5579,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2420,Z6821,Z2420,Z2420⟩,⟨Z3503,Z7334,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R Z7479 u110 110),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z4948 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z6090,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6980,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4114,(R Z7656 u110 110),(R u68 Z361 68)⟩,⟨Z1178,(R Z5133 u86 86),Z1178,Z1178⟩,⟨(R u103 Z2009 103),Z6378,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2940 121),(R Z7120 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4278,(R Z7762 u64 64),(R Z621 u14 14)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5339,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2222,(R Z6706 u64 64),Z2222,Z2222⟩,⟨Z3331,Z7232,Z3331,Z3331⟩⟩,⟨⟨Z747,Z4620,Z747,Z747⟩,⟨(R u91 Z1590 91),Z5697,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2461 48),(R Z6847 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3586,Z7385,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7397 u64 64),(R u1 Z5 1)⟩,⟨Z752,Z4632,Z752,Z752⟩,⟨Z1595,Z5790,Z1595,Z1595⟩,⟨(R u48 Z2472 48),Z6860,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R (R Z7485 u64 64) u110 110),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),Z4971,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z6106 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6989,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4122 u86 86),Z7661,(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),(R Z5159 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u103 Z2014 103),Z6402,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z7127 u64 64) u74 74),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z631 78),Z4294,(R Z7768 u64 64),(R u78 Z631 78)⟩,⟨Z1394,(R Z5359 u120 120),Z1394,Z1394⟩,⟨(R Z2236 u123 123),Z6720,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3351,(R Z7237 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z7426,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5827,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2582,Z6903,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z207 65),Z3874,Z7520,(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z5028,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z6174,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4159 u86 86),(R Z7682 u110 110),(R Z436 u74 74)⟩,⟨(R u57 Z1242 57),(R Z5186 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2050 48),Z6482,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7162 u64 64) u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4392,(R Z7832 u64 64),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨Z2304,Z6752,Z2304,Z2304⟩,⟨Z3390,Z7257,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7447,Z88⟩,⟨Z892,(R Z4720 u120 120),Z892,Z892⟩,⟨(R Z1736 u42 42),(R Z5958 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6929,Z2658,Z2658⟩⟩,⟨⟨(R Z277 u86 86),(R Z4049 u86 86),Z7572,(R Z277 u86 86)⟩,⟨Z1098,(R Z5061 u86 86),Z1098,Z1098⟩,⟨Z1935,(R Z6278 u110 110),Z1935,Z1935⟩,⟨(R u53 Z2817 53),(R Z7072 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4186 u86 86),Z7712,(R u91 Z535 91)⟩,⟨Z1299,Z5233,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6541,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7190,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z716,Z4420,Z716,Z716⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨(R u48 Z2362 48),Z6790,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3460,(R Z7292 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,Z7465,(R u4 Z154 4)⟩,⟨(R u91 Z948 91),Z4928,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1790 u39 39),(R Z6030 u74 74),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2701 124),(R Z6955 u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z334,Z4091,(R Z7642 u64 64),Z334⟩,⟨Z1158,(R Z5103 u86 86),Z1158,Z1158⟩,⟨Z1969,(R Z6334 u110 110),Z1969,Z1969⟩,⟨(R u57 Z2914 57),(R Z7107 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4239 u120 120),(R Z7740 u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5306,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2204,(R Z6658 u110 110),Z2204,Z2204⟩,⟨(R Z3258 u123 123),Z7212,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z736,Z4512,Z736,Z736⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨(R u103 Z2442 103),(R Z6828 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3530,Z7347,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7402,(R u1 Z12 1)⟩,⟨Z757,(R Z4636 u120 120),Z757,Z757⟩,⟨Z1599,(R Z5803 u120 120),Z1599,Z1599⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6873 u64 64),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3831,Z7501,(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),Z4977,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z6118 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6995,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4127 u86 86),Z7667,(R u68 Z379 68)⟩,⟨(R u32 Z1196 32),(R Z5164 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u103 Z2021 103),(R Z6434 u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3010 57),(R Z7135 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4300 u120 120),(R (R Z7793 u64 64) u110 110),(R u78 Z635 78)⟩,⟨(R u91 Z1422 91),Z5385,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2241 u123 123),Z6728,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7431,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4695 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5834 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2602,Z6908,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3878,Z7529,(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),Z5035,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z6198,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z7042 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4167 u86 86),(R Z7687 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1254 57),Z5194,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6492 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7171 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4400,(R Z7837 u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1475,Z5523,Z1475,Z1475⟩,⟨Z2319,(R Z6763 u64 64),Z2319,Z2319⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7451,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z913 u86 86),(R Z4905 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1744,Z5974,Z1744,Z1744⟩,⟨(R Z2663 u123 123),Z6934,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z302,Z4054,(R Z7587 u64 64),Z302⟩,⟨Z1102,(R (R Z5069 u86 86) u120 120),Z1102,Z1102⟩,⟨Z1944,Z6294,Z1944,Z1944⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7076 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4200,Z7721,(R u4 Z548 4)⟩,⟨Z1305,(R Z5254 u120 120),Z1305,Z1305⟩,⟨(R u106 Z2164 106),(R Z6553 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3211,Z7194,Z3211,Z3211⟩⟩,⟨⟨Z720,Z4480,Z720,Z720⟩,⟨Z1505,Z5564,Z1505,Z1505⟩,⟨(R u48 Z2405 48),Z6795,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3783,Z7472,(R u4 Z158 4)⟩,⟨Z956,Z4935,Z956,Z956⟩,⟨(R u103 Z1802 103),Z6050,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2724 53),Z6971,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4103,Z7647,(R u4 Z341 4)⟩,⟨Z1163,(R Z5110 u86 86),Z1163,Z1163⟩,⟨(R Z1974 u110 110),(R Z6346 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7112 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4250,(R Z7753 u64 64),Z599⟩,⟨(R u91 Z1372 91),Z5328,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2212,(R Z6674 u110 110),Z2212,Z2212⟩,⟨(R u124 Z3291 124),Z7216,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z740,Z4602,Z740,Z740⟩,⟨(R u32 Z1561 32),Z5678,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2446,Z6833,Z2446,Z2446⟩,⟨Z3538,Z7356,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z7410 u64 64),(R u1 Z17 1)⟩,⟨(R u32 Z766 32),Z4673,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1609 32),Z5809,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6887 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3837,Z7506,(R u1 Z181 1)⟩,⟨(R u68 Z1010 68),Z4996,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z6130 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z7003,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u86 86),Z7673,(R u1 Z392 1)⟩,⟨Z1205,(R Z5170 u86 86),Z1205,Z1205⟩,⟨(R u103 Z2026 103),Z6453,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3096 124),(R Z7143 u74 74),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z644,Z4312,(R (R Z7814 u64 64) u110 110),Z644⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5392,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6736 u74 74),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3375,(R Z7247 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7435,Z35⟩,⟨Z871,Z4705,Z871,Z871⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z6914,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,Z7543,(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),(R Z5047 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6222,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2784 117),(R Z7057 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4172 u86 86),Z7695,(R Z514 u27 27)⟩,⟨(R u121 Z1271 121),Z5206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z6512,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3175,Z7178,Z3175,Z3175⟩⟩,⟨⟨Z708,Z4404,(R (R Z7845 u64 64) u110 110),Z708⟩,⟨Z1484,(R Z5528 u120 120),Z1484,Z1484⟩,⟨(R Z2342 u110 110),Z6779,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3424,(R Z7277 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,Z7455,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,(R Z4913 u86 86),Z917,Z917⟩,⟨(R u106 Z1755 106),Z5986,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2669,Z6938,Z2669,Z2669⟩⟩,⟨⟨(R Z307 u39 39),Z4066,(R Z7627 u110 110),(R Z307 u39 39)⟩,⟨Z1143,(R Z5076 u86 86),Z1143,Z1143⟩,⟨Z1948,Z6309,Z1948,Z1948⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7083 u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4222,(R Z7728 u110 110),(R u4 Z557 4)⟩,⟨Z1313,Z5284,Z1313,Z1313⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z6568 u64 64),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R Z3233 u64 64),Z7200,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z725,Z4491,Z725,Z725⟩,⟨(R u32 Z1513 32),Z5575,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2413,Z6818,Z2413,Z2413⟩,⟨Z3498,(R Z7306 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7476,(R u68 Z162 68)⟩,⟨Z970,Z4943,Z970,Z970⟩,⟨Z1815,Z6074,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4107 u120 120),(R Z7651 u64 64),(R u4 Z351 4)⟩,⟨Z1174,(R Z5129 u86 86),Z1174,Z1174⟩,⟨(R u103 Z2005 103),Z6358,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2928 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z4266,(R Z7758 u64 64),Z618⟩,⟨(R u91 Z1379 91),Z5335,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2217,(R Z6694 u110 110),Z2217,Z2217⟩,⟨Z3321,Z7228,Z3321,Z3321⟩⟩,⟨⟨Z744,Z4614,Z744,Z744⟩,⟨Z1568,(R Z5683 u120 120),Z1568,Z1568⟩,⟨(R u48 Z2456 48),(R Z6838 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3566,(R Z7369 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7421,(R u65 Z22 65)⟩,⟨(R u78 Z785 78),(R Z4680 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1617 32),Z5816,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6899 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3861,(R Z7511 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1016 68),Z5021,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R Z6158 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z7015 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4143 u86 86),(R Z7677 u64 64),(R u65 Z427 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5181 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2030,Z6471,Z2030,Z2030⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7152 u74 74),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4376,(R Z7827 u110 110),(R u78 Z681 78)⟩,⟨Z1459,Z5403,Z1459,Z1459⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6746 u74 74),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3384,Z7252,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,Z7441,(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,(R Z4714 u120 120),Z885,Z885⟩,⟨Z1715,(R Z5865 u120 120),Z1715,Z1715⟩,⟨Z2634,Z6920,Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),Z3886,(R Z7561 u110 110),(R Z254 u14 14)⟩,⟨Z1088,(R Z5053 u120 120),Z1088,Z1088⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨Z2806,(R Z7068 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z525 91),(R Z4181 u86 86),(R Z7704 u64 64),(R u91 Z525 91)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3181 u64 64),Z7186,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z712,(R Z4408 u120 120),(R (R Z7850 u64 64) u110 110),Z712⟩,⟨Z1496,Z5553,Z1496,Z1496⟩,⟨Z2347,Z6785,Z2347,Z2347⟩,⟨Z3430,(R Z7287 u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3761,Z7459,(R u4 Z149 4)⟩,⟨Z940,(R Z4919 u86 86),Z940,Z940⟩,⟨Z1779,(R Z6014 u110 110),Z1779,Z1779⟩,⟨Z2679,Z6944,Z2679,Z2679⟩⟩,⟨⟨(R u103 Z322 103),Z4086,Z7637,(R u103 Z322 103)⟩,⟨Z1152,(R Z5083 u86 86),Z1152,Z1152⟩,⟨Z1957,Z6322,Z1957,Z1957⟩,⟨(R Z2881 u64 64),(R (R Z7091 u74 74) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4232,(R Z7732 u64 64),(R u4 Z564 4)⟩,⟨(R Z1336 u122 122),(R Z5299 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2193,(R Z6638 u110 110),Z2193,Z2193⟩,⟨Z3245,Z7205,Z3245,Z3245⟩⟩,⟨⟨Z732,(R Z4500 u120 120),Z732,Z732⟩,⟨Z1533,Z5580,Z1533,Z1533⟩,⟨(R u103 Z2438 103),Z6823,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,Z7480,(R u68 Z166 68)⟩,⟨(R u4 Z980 4),Z4950,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z6094,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z6981 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4115,Z7657,(R u68 Z365 68)⟩,⟨Z1179,(R (R Z5134 u86 86) u120 120),Z1179,Z1179⟩,⟨(R u103 Z2010 103),(R Z6386 u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2941 121),(R Z7122 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4282,(R Z7763 u110 110),(R u78 Z626 78)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5354,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2224,(R Z6710 u64 64),Z2224,Z2224⟩,⟨Z3335,Z7233,Z3335,Z3335⟩⟩,⟨⟨Z748,Z4626,Z748,Z748⟩,⟨(R u91 Z1591 91),(R Z5698 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u48 Z2463 48),Z6850,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3587,(R Z7387 u64 64),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7399,(R u1 Z8 1)⟩,⟨Z753,(R Z4633 u120 120),Z753,Z753⟩,⟨(R u91 Z1596 91),(R Z5792 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6862 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3828,Z7486,(R u68 Z171 68)⟩,⟨(R u4 Z989 4),Z4973,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z6110 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6990,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4124 u86 86),(R Z7663 u110 110),(R u68 Z373 68)⟩,⟨Z1186,(R Z5160 u86 86),Z1186,Z1186⟩,⟨(R u103 Z2016 103),Z6409,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2951 57),(R Z7128 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4296,(R Z7778 u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),Z5361,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2238 u123 123),Z6722,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,Z7428,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5828 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2583,Z6905,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R Z7521 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1033 53),Z5030,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1891 53),Z6178,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),(R Z7035 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4160 u86 86),(R Z7683 u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1244 57),(R (R Z5188 u86 86) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2053 u39 39),Z6486,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7168 u74 74) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4397,(R Z7833 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1472,(R Z5413 u120 120),Z1472,Z1472⟩,⟨Z2310,Z6753,Z2310,Z2310⟩,⟨Z3412,Z7259,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,Z7448,(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,Z4730,Z899,Z899⟩,⟨(R Z1737 u42 42),Z5962,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2660 u123 123),Z6930,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z281,(R Z4050 u86 86),Z7576,Z281⟩,⟨Z1099,(R Z5064 u86 86),Z1099,Z1099⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7073 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4188 u86 86),Z7716,(R u91 Z538 91)⟩,⟨Z1300,Z5234,Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6545,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3206 u122 122),Z7191,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z717,Z4477,Z717,Z717⟩,⟨(R u32 Z1501 32),Z5560,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,⟨Z3462,Z7295,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,Z7466,(R u4 Z155 4)⟩,⟨Z950,Z4931,Z950,Z950⟩,⟨(R Z1791 u39 39),Z6034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2707 124),Z6956,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4092,Z7643,(R u4 Z335 4)⟩,⟨Z1160,(R Z5106 u86 86),Z1160,Z1160⟩,⟨(R Z1971 u110 110),Z6338,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7108 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4240 u120 120),(R Z7747 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1368 91),(R Z5308 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2207,Z6662,Z2207,Z2207⟩,⟨(R Z3259 u123 123),Z7213,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z737,Z4590,Z737,Z737⟩,⟨(R u32 Z1555 32),Z5674,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2443,Z6830,Z2443,Z2443⟩,⟨Z3531,Z7351,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7405,(R u1 Z13 1)⟩,⟨Z758,Z4644,Z758,Z758⟩,⟨(R Z1603 u96 96),Z5805,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6880 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3832,Z7502,Z175⟩,⟨(R u68 Z1004 68),Z4978,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R Z6122 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R Z6997 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,(R Z4128 u86 86),(R Z7669 u110 110),Z384⟩,⟨(R u32 Z1197 32),(R Z5166 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u103 Z2023 103),Z6442,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z3011 57),(R (R Z7136 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z637,Z4306,(R Z7795 u64 64),Z637⟩,⟨(R u91 Z1423 91),(R Z5386 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨Z3359,(R Z7244 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,Z7432,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4696 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5837,Z1659,Z1659⟩,⟨Z2605,Z6909,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R Z7530 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R Z5043 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z6206,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R Z7043 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,(R Z4168 u86 86),Z7689,Z493⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5200,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z6493,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z705,Z4401,(R (R Z7839 u64 64) u110 110),Z705⟩,⟨Z1476,Z5524,Z1476,Z1476⟩,⟨Z2320,Z6767,Z2320,Z2320⟩,⟨Z3418,Z7266,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R Z7452 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,(R Z4907 u86 86),Z914,Z914⟩,⟨(R u106 Z1746 106),Z5978,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2665 u123 123),Z6935,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z303 u39 39),Z4056,(R Z7596 u64 64),(R Z303 u39 39)⟩,⟨Z1129,(R Z5071 u86 86),Z1129,Z1129⟩,⟨Z1945,Z6298,Z1945,Z1945⟩,⟨(R u117 Z2845 117),(R (R Z7078 u74 74) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4206,(R Z7722 u64 64),(R u4 Z551 4)⟩,⟨Z1308,Z5257,Z1308,Z1308⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6557,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3229,Z7196,Z3229,Z3229⟩⟩,⟨⟨Z722,Z4482,Z722,Z722⟩,⟨Z1507,Z5565,Z1507,Z1507⟩,⟨(R u48 Z2407 48),Z6800,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3493,(R Z7303 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,(R Z7473 u64 64),(R u68 Z159 68)⟩,⟨(R u91 Z958 91),Z4936,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1803 103),Z6054,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2725 53),Z6972,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4104,(R Z7648 u110 110),(R u4 Z345 4)⟩,⟨Z1165,(R (R Z5111 u86 86) u120 120),Z1165,Z1165⟩,⟨(R Z1975 u110 110),(R Z6348 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2921 57),(R (R Z7114 u74 74) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z612,Z4252,Z7754,Z612⟩,⟨(R u91 Z1373 91),Z5331,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2214,Z6682,Z2214,Z2214⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7223 u110 110),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z741,Z4604,Z741,Z741⟩,⟨(R u32 Z1562 32),Z5679,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u103 Z2447 103),(R Z6835 u110 110),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3540,(R Z7361 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7411,(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4675,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u32 Z1611 32),Z5810,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6889 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3839,(R Z7508 u110 110),(R u1 Z182 1)⟩,⟨(R u68 Z1012 68),(R Z4998 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R Z6142 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z7005 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u86 86),(R Z7674 u110 110),(R u1 Z398 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5171 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u103 Z2027 103),Z6454,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3097 124),(R Z7146 u74 74),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z645,Z4373,(R Z7816 u64 64),Z645⟩,⟨(R u124 Z1435 124),(R Z5393 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6737 u74 74),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3376,Z7248,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7436,(R u4 (R u1 Z36 1) 4)⟩,⟨Z875,Z4706,Z875,Z875⟩,⟨(R u65 Z1700 65),(R Z5858 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z6915,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z7553 u110 110),(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),Z5049,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6226,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),(R Z7062 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z515,(R (R Z4174 u86 86) u120 120),(R Z7696 u64 64),Z515⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5207,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2100 57),(R Z6518 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3177,Z7179,Z3177,Z3177⟩⟩,⟨⟨Z709,(R Z4405 u120 120),(R Z7847 u64 64),Z709⟩,⟨Z1485,Z5530,Z1485,Z1485⟩,⟨(R Z2344 u110 110),Z6781,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3425,(R Z7279 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3758,Z7456,(R u4 Z145 4)⟩,⟨Z924,(R Z4915 u86 86),Z924,Z924⟩,⟨Z1761,Z5989,Z1761,Z1761⟩,⟨Z2672,Z6940,Z2672,Z2672⟩⟩,⟨⟨Z315,Z4068,Z7633,Z315⟩,⟨Z1146,(R Z5079 u86 86),Z1146,Z1146⟩,⟨Z1949,Z6310,Z1949,Z1949⟩,⟨Z2866,(R Z7084 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z560 4),Z4229,(R (R Z7729 u64 64) u110 110),(R u4 Z560 4)⟩,⟨Z1316,(R Z5288 u120 120),Z1316,Z1316⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z6594,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7201 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z728,Z4493,Z728,Z728⟩,⟨(R u32 Z1515 32),Z5576,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2414,Z6819,Z2414,Z2414⟩,⟨Z3500,Z7314,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,Z7477,(R u68 Z163 68)⟩,⟨(R u4 Z973 4),Z4944,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6978 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4108 u120 120),Z7653,(R u4 Z352 4)⟩,⟨Z1176,(R Z5130 u86 86),Z1176,Z1176⟩,⟨(R u103 Z2007 103),Z6361,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2929 57),(R Z7118 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,Z4267,(R Z7759 u110 110),Z619⟩,⟨(R u91 Z1381 91),(R Z5336 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2219,(R (R Z6698 u64 64) u110 110),Z2219,Z2219⟩,⟨Z3323,Z7229,Z3323,Z3323⟩⟩,⟨⟨Z745,Z4616,Z745,Z745⟩,⟨Z1569,Z5686,Z1569,Z1569⟩,⟨(R u48 Z2458 48),Z6842,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3568,Z7371,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7422 u64 64),(R u65 Z23 65)⟩,⟨(R u78 Z786 78),Z4686,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1618 32),Z5823,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2560,(R (R Z6900 u64 64) u74 74),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z193 1),Z3866,Z7513,(R u1 Z193 1)⟩,⟨Z1023,Z5024,Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z6162 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z7021 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),(R Z4144 u86 86),(R Z7678 u110 110),(R u65 Z428 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5182 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2042,Z6474,Z2042,Z2042⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7156 u74 74),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4386,(R Z7828 u110 110),(R u78 Z686 78)⟩,⟨Z1464,(R Z5404 u120 120),Z1464,Z1464⟩,⟨Z2295,(R (R Z6747 u64 64) u74 74),Z2295,Z2295⟩,⟨Z3385,(R Z7253 u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7442,(R u68 (R u65 Z62 65) 68)⟩,⟨Z887,(R Z4715 u120 120),Z887,Z887⟩,⟨Z1724,(R Z5871 u120 120),Z1724,Z1724⟩,⟨Z2635,Z6921,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z256 78),Z3899,(R Z7562 u110 110),(R u78 Z256 78)⟩,⟨Z1090,Z5056,Z1090,Z1090⟩,⟨Z1928,Z6253,Z1928,Z1928⟩,⟨(R u53 Z2807 53),(R Z7069 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4182 u86 86),Z7706,(R u91 Z529 91)⟩,⟨(R u121 Z1280 121),Z5229,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6532 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3182 u64 64),(R Z7187 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z713,Z4414,(R (R Z7851 u64 64) u110 110),Z713⟩,⟨Z1497,Z5554,Z1497,Z1497⟩,⟨(R u48 Z2350 48),Z6786,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3441,(R (R Z7289 u64 64) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3762,(R Z7460 u64 64),(R u4 Z151 4)⟩,⟨(R Z941 u27 27),(R Z4920 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1787 u39 39),Z6018,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2690 u60 60),(R Z6945 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u103 Z323 103),Z4087,(R Z7639 u110 110),(R u103 Z323 103)⟩,⟨Z1153,(R (R Z5084 u86 86) u120 120),Z1153,Z1153⟩,⟨Z1962,Z6326,Z1962,Z1962⟩,⟨(R Z2883 u64 64),(R Z7092 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4233,Z7735,(R u4 Z566 4)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5301,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2194,Z6642,Z2194,Z2194⟩,⟨Z3246,Z7206,Z3246,Z3246⟩⟩,⟨⟨Z733,Z4506,Z733,Z733⟩,⟨(R u78 Z1536 78),(R Z5582 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2439,(R Z6825 u110 110),Z2439,Z2439⟩,⟨Z3506,Z7340,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R Z7482 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),Z4951,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z6098 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6984,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4116,Z7658,(R u68 Z366 68)⟩,⟨Z1180,(R Z5136 u86 86),Z1180,Z1180⟩,⟨(R u103 Z2011 103),Z6390,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2942 121),(R (R Z7124 u74 74) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4284,(R Z7764 u110 110),(R u78 Z627 78)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5355,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2228,(R Z6713 u74 74),Z2228,Z2228⟩,⟨Z3337,(R Z7234 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4628,Z749,Z749⟩,⟨(R u91 Z1592 91),Z5701,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2465 48),(R Z6852 u110 110),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3589,(R (R Z7394 u64 64) u110 110),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7400,(R u1 Z9 1)⟩,⟨Z755,(R Z4634 u120 120),Z755,Z755⟩,⟨(R u91 Z1597 91),Z5794,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6870 u110 110),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3829,(R Z7487 u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),Z4974,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z6112 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6991 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4125 u86 86),Z7665,(R u68 Z377 68)⟩,⟨(R u32 Z1191 32),(R (R Z5161 u86 86) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2018 103),Z6422,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2953 57),(R Z7131 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4297 u120 120),(R Z7790 u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5362,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2239 u123 123),Z6725,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3353,Z7239,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7429,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4693 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5831,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2585,Z6906,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3876,Z7525,(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R Z5032 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1893 u39 39),Z6182,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2758 53),(R Z7038 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4165 u86 86),(R (R Z7684 u64 64) u110 110),(R Z464 u42 42)⟩,⟨(R u57 Z1245 57),(R (R Z5189 u86 86) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u103 Z2057 103),(R Z6489 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4398,Z7834,(R (R u78 Z702 78) u110 110)⟩,⟨Z1473,(R Z5414 u120 120),Z1473,Z1473⟩,⟨Z2316,Z6755,Z2316,Z2316⟩,⟨Z3413,(R Z7261 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R Z7449 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z905,Z4732,Z905,Z905⟩,⟨(R Z1738 u42 42),Z5966,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2661 u123 123),(R Z6931 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z289,(R Z4051 u86 86),(R Z7577 u64 64),Z289⟩,⟨Z1100,(R Z5065 u86 86),Z1100,Z1100⟩,⟨Z1939,Z6286,Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R Z7074 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,Z4190,(R Z7719 u110 110),Z541⟩,⟨Z1302,Z5249,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z6546,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7192,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z718,Z4478,Z718,Z718⟩,⟨(R u32 Z1502 32),Z5561,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u48 Z2402 48),(R Z6792 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,Z7297,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R Z7467 u64 64),(R u4 Z156 4)⟩,⟨(R u91 Z952 91),Z4932,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1796 103),Z6042,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2715 u120 120),Z6957,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4098,Z7644,(R u4 Z339 4)⟩,⟨Z1161,(R Z5107 u86 86),Z1161,Z1161⟩,⟨(R Z1972 u110 110),Z6342,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7109 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4246,Z7749,(R u68 Z590 68)⟩,⟨(R u91 Z1369 91),(R Z5309 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2210,Z6666,Z2210,Z2210⟩,⟨(R Z3260 u123 123),(R Z7214 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z738,Z4592,Z738,Z738⟩,⟨(R u32 Z1556 32),Z5675,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u103 Z2444 103),Z6831,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3534,(R Z7352 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7407 u110 110),(R u1 Z14 1)⟩,⟨(R u32 Z764 32),Z4646,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1607 32),Z5806,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,Z7503,(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),Z4993,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z6126 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6998,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,(R Z4133 u86 86),Z7671,Z387⟩,⟨(R u32 Z1200 32),(R Z5167 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2024 103),(R Z6446 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3013 57),(R Z7139 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z639,Z4308,(R Z7807 u64 64),Z639⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5389,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u48 Z2247 48),(R Z6733 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3372,Z7245,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R Z7433 u64 64),(R u65 Z33 65)⟩,⟨Z859,Z4701,Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5853 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u122 122),Z6911,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z225,Z3880,Z7536,Z225⟩,⟨(R u117 Z1064 117),Z5045,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7051 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z500,(R Z4169 u86 86),Z7691,Z500⟩,⟨(R u121 Z1268 121),Z5202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7173,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z706,Z4402,(R Z7841 u64 64),Z706⟩,⟨Z1479,Z5526,Z1479,Z1479⟩,⟨Z2321,Z6768,Z2321,Z2321⟩,⟨Z3420,Z7270,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7453,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z915 u86 86),(R Z4909 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z1749 106),Z5982,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2666,Z6936,Z2666,Z2666⟩⟩,⟨⟨(R Z304 u39 39),Z4058,(R Z7619 u110 110),(R Z304 u39 39)⟩,⟨Z1135,(R Z5072 u86 86),Z1135,Z1135⟩,⟨Z1946,Z6302,Z1946,Z1946⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7080 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4208,(R Z7726 u64 64),(R u4 Z554 4)⟩,⟨Z1309,Z5280,Z1309,Z1309⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z6561,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z3231,(R Z7198 u110 110),Z3231,Z3231⟩⟩,⟨⟨Z723,Z4484,Z723,Z723⟩,⟨Z1509,Z5572,Z1509,Z1509⟩,⟨(R u48 Z2408 48),Z6803,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3495,Z7304,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7474,(R u68 Z160 68)⟩,⟨(R u91 Z961 91),Z4938,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,Z6058,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6973,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4105 u120 120),Z7649,(R u4 Z346 4)⟩,⟨Z1169,(R Z5113 u86 86),Z1169,Z1169⟩,⟨(R Z1976 u110 110),Z6350,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7115 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z614,Z4258,(R Z7755 u110 110),Z614⟩,⟨(R u91 Z1375 91),Z5332,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2215,(R Z6686 u64 64),Z2215,Z2215⟩,⟨Z3317,(R Z7226 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z742,(R Z4606 u120 120),Z742,Z742⟩,⟨(R u32 Z1563 32),Z5681,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2450 u112 112),Z6836,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3550,Z7364,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7412,(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4676,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u32 Z1612 32),(R Z5812 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6890 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3840,Z7509,(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),Z5000,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R Z6146 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7007,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4141 u86 86),Z7675,(R u1 Z404 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5178 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u103 Z2028 103),Z6469,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3098 124),(R (R Z7148 u74 74) u110 110),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z651,Z4374,(R Z7819 u110 110),Z651⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨(R u124 Z2278 124),(R Z6742 u74 74),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3378,Z7250,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3679,Z7438,(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,Z4708,Z877,Z877⟩,⟨Z1706,(R Z5859 u120 120),Z1706,Z1706⟩,⟨Z2613,(R Z6916 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z251,Z3884,Z7555,Z251⟩,⟨(R Z1070 u86 86),Z5050,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1914 117),(R Z6230 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z7066 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4175 u86 86) u120 120),Z7699,(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5223,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2102 57),Z6526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3179 u64 64),Z7182,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z710,(R Z4406 u120 120),(R Z7848 u64 64),Z710⟩,⟨Z1487,Z5531,Z1487,Z1487⟩,⟨(R Z2345 u110 110),Z6782,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3759,(R Z7457 u110 110),(R u4 Z146 4)⟩,⟨Z930,(R Z4916 u86 86),Z930,Z930⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨Z2673,(R Z6942 u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z316 103),Z4076,Z7634,(R u103 Z316 103)⟩,⟨Z1150,(R Z5080 u86 86),Z1150,Z1150⟩,⟨Z1950,Z6314,Z1950,Z1950⟩,⟨Z2878,(R Z7085 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4230,Z7730,(R u4 Z561 4)⟩,⟨Z1319,Z5290,Z1319,Z1319⟩,⟨Z2189,(R Z6600 u64 64),Z2189,Z2189⟩,⟨(R Z3235 u64 64),Z7203,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z729,Z4496,Z729,Z729⟩,⟨Z1518,(R Z5577 u120 120),Z1518,Z1518⟩,⟨Z2417,Z6820,Z2417,Z2417⟩,⟨Z3501,Z7332,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R Z7478 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),Z4946,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z6086 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6979,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4113,Z7654,(R u4 Z353 4)⟩,⟨Z1177,(R Z5132 u86 86),Z1177,Z1177⟩,⟨(R u103 Z2008 103),Z6362,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2939 121),(R Z7119 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4268,Z7760,(R Z620 u14 14)⟩,⟨(R u91 Z1384 91),Z5338,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2220,Z6702,Z2220,Z2220⟩,⟨Z3325,Z7230,Z3325,Z3325⟩⟩,⟨⟨Z746,Z4618,Z746,Z746⟩,⟨Z1573,(R Z5694 u120 120),Z1573,Z1573⟩,⟨(R u48 Z2459 48),(R Z6844 u110 110),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3585,(R Z7384 u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7423,(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4687,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1620 32),(R Z5824 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,Z6901,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z202 65),Z3868,Z7516,(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R Z5025 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R Z6164 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z7023 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u86 86),Z7679,(R u65 Z430 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5183 u86 86) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u48 Z2044 48),(R Z6477 u110 110),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7159 u74 74) u110 110),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4388,(R (R Z7829 u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1469,Z5407,Z1469,Z1469⟩,⟨Z2297,Z6749,Z2297,Z2297⟩,⟨Z3386,Z7254,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R Z7443 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,(R Z4716 u120 120),Z888,Z888⟩,⟨(R Z1734 u42 42),Z5914,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6923,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3954,(R (R Z7563 u64 64) u110 110),(R u78 Z263 78)⟩,⟨Z1093,(R Z5057 u86 86),Z1093,Z1093⟩,⟨Z1931,Z6266,Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R Z7070 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4183 u86 86),Z7710,(R u91 Z531 91)⟩,⟨Z1288,Z5230,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6533,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3183,Z7188,Z3183,Z3183⟩⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨Z1498,(R Z5555 u120 120),Z1498,Z1498⟩,⟨(R u48 Z2351 48),Z6787,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,Z7290,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,Z7461,(R u4 Z152 4)⟩,⟨(R Z943 u27 27),Z4923,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1788 u39 39),Z6022,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2691 u60 60),Z6947,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u103 Z327 103),Z4088,Z7640,(R u103 Z327 103)⟩,⟨Z1154,(R Z5086 u86 86),Z1154,Z1154⟩,⟨Z1963,Z6328,Z1963,Z1963⟩,⟨(R Z2884 u64 64),(R Z7093 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4236,Z7736,(R u68 Z577 68)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5302,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2196,(R Z6650 u64 64),Z2196,Z2196⟩,⟨Z3247,Z7209,Z3247,Z3247⟩⟩,⟨⟨Z734,Z4508,Z734,Z734⟩,⟨(R u78 Z1545 78),(R Z5583 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2440,Z6826,Z2440,Z2440⟩,⟨Z3527,Z7341,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R Z7483 u110 110),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),Z4967,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z6100 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6986,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4118,(R Z7659 u64 64),(R u68 Z367 68)⟩,⟨Z1181,(R Z5137 u86 86),Z1181,Z1181⟩,⟨(R u103 Z2012 103),Z6394,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2943 121),(R Z7125 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4290,(R (R Z7765 u64 64) u110 110),(R u78 Z628 78)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5357,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2230,Z6716,Z2230,Z2230⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩,⟨⟨Z750,Z4629,Z750,Z750⟩,⟨Z1593,(R Z5703 u120 120),Z1593,Z1593⟩,⟨(R u48 Z2467 48),Z6854,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3591,Z7395,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36312 ok36312)
