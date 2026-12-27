import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s39712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7010609506107596963860) (lf 90117)) (node (lf 3288670245) (lf 119855827910746) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 8855464078357723643962) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1022421580158320678) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 3539291) (lf 8560009910810986151962) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 113255335444508) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080978823360118984) (lf 139654083887216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856689) (lf 675618010907656204) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 229383) (lf 990900780410650656) (lf 7748434236364146507923)) (node (lf 1098979476094877844) (lf 918828888426643500) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 136354006220952) (lf 8486529212276024311894) (lf 136354006220952) (lf 136354006220952)) (node (lf 16577781975) (lf 891803990382395404) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797007) (lf 12482723845) (lf 7674692312553558081592) (lf 10805797007)) (node (lf 17114325167) (lf 1026916379263762478) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 1022421578950361108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 16913465584) (lf 6936723447322287325198) (lf 16913465584) (lf 16913465584)))) (node (node (node (lf 1204359) (lf 3244349) (lf 7010456384819777716246) (lf 1204359)) (node (lf 8560118009301034123428) (lf 94561624227868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12248998395249496195084) (lf 13825212494) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 1022431476434206768) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 990893083426488346) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 1117010363385823260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 9371909871923351961676) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 747678904554258444) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 136348502523932) (lf 7674692301558441803812) (lf 118207768879251)) (node (lf 66524279136281) (lf 1135001672419639340) (lf 66524279136281) (lf 66524279136281)) (node (lf 14698504347) (lf 9150621013826612281444) (lf 14698504347) (lf 14698504347)) (node (lf 16712114361) (lf 120958627545100) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237135) (lf 13825515598) (lf 7674728343549600366652) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 16107044918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 1130507970141470742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326221) (lf 7969840194643703595022) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3293511) (lf 990883187553255446) (lf 1105927)) (node (lf 1417261) (lf 113254932594716) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551622) (lf 119861129461846) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906480301) (lf 1022425979681292348) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 3359091) (lf 6789149504627947126816) (lf 1140973581)) (node (lf 132503030833321) (lf 1117019159478976540) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 8855419053356566134862) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 855766396733407244) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 7969840207837843128358) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 837765193840148526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089167) (lf 124807320944652) (lf 2089167) (lf 2089167)) (node (lf 2056379) (lf 120960238354444) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 15301927012) (lf 990900782826569796) (lf 12013854883)) (node (lf 127008023060679) (lf 1035945568885194806) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1022431474957811738) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3473749) (lf 8560136009401529499670) (lf 598057)) (node (lf 130304812884133) (lf 14630469660) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 15435874400) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 124809335308356) (lf 17114718439) (lf 17114718439))) (node (node (lf 936845490254913678) (lf 3441021) (lf 7969822190140798730272) (lf 936845490254913678)) (node (lf 12685090995) (lf 102266124582956) (lf 12685090995) (lf 12685090995)) (node (lf 48934106603545) (lf 125351037239380) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 747685501624123404) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 442373) (lf 990895283926171696) (lf 14698111115)) (node (lf 1423171021246398492) (lf 918829987938271278) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 57731139018789) (lf 1022413881966198798) (lf 57731139018789) (lf 57731139018789)) (node (lf 1720444884832075838) (lf 6125012664882062114830) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88858040197222780681601030) (lf 17046757502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 124809335013408) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260709) (lf 990879888884105236) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3211577) (lf 8560136008302017871892) (lf 155655)) (node (lf 7046832169) (lf 138546787385351) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 13690896460) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3440993) (lf 7010510430214329516058) (lf 1812062219)) (node (lf 97318524477583) (lf 1035941170838618140) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360086160) (lf 7896134317226884448332) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175145137) (lf 792711602964119564) (lf 16175145137) (lf 16175145137))) (node (node (lf 83418980732527781374738436) (lf 113258757996572) (lf 990910676015448096) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 7896134299634698403884) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 1135026961187078234) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 846773490995822604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819112087) (lf 927843786880041018) (lf 7969849224932702535736) (lf 12819112087)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 1022431474555158548) (lf 135805324288199) (lf 135805324288199)) (node (lf 3383707) (lf 990883187016384526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3309887) (lf 6789122477532624715798) (lf 1597579)) (node (lf 3959808043) (lf 1116987273641295900) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 136353267253326) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 1022420481854636088) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 990895282449776666) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 1035947767908483100) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 8855464088253328293964) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056437) (lf 855765297221763084) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 837764097751072812) (lf 6936768496512700645414) (lf 2214797335)) (node (lf 1405189058262794264) (lf 9150620983040286703660) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16913244378) (lf 124805710831654) (lf 16913244378) (lf 16913244378)) (node (lf 16712016089) (lf 120958896013324) (lf 16712016089) (lf 16712016089))) (node (node (lf 1318945) (lf 1089620) (lf 990906279847919676) (lf 1318945)) (node (lf 918844288368394372) (lf 112156629106742) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 1022435872735952918) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260687) (lf 990896381156114446) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3440973) (lf 990888685111476246) (lf 581639)) (node (lf 26941055082509) (lf 125351036895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 131955757547606) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1022435875286089788) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 3539315) (lf 990883188224344096) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 1144050653250650140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 9150611994532729618510) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 120956345565196) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 11677319173) (lf 990896382766727206) (lf 12416458905)) (node (lf 103916399583387) (lf 113261375242286) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769312) (lf 124808529051660) (lf 193520556769312) (lf 193520556769312)) (node (lf 1711436586065756220) (lf 6124985643284297842702) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274378863047984037892) (lf 16107044869) (lf 8560262135479863541828) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 1117012562409111606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1044959918455324698) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3424599) (lf 8560145016600784257046) (lf 1384583)) (node (lf 1062952877965025450) (lf 16107044892) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 62128917192721) (lf 17046683744) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 124809335324742) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3359103) (lf 7305757417884556427296) (lf 3422724115)) (node (lf 12685041813) (lf 112161729380396) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769429) (lf 1035953265466703956) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 855771894291628044) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 112159112134710) (lf 7969849220534656024624) (lf 981886983751221386)) (node (lf 139100906021037) (lf 9298086850338686091310) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598382910851810972958756) (lf 1130507969604599822) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 2089199) (lf 7010456380421731205134) (lf 2089199) (lf 2089199))) (node (node (lf 127005338443943) (lf 1035941173053407310) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 126456320278586) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022413883442593828) (lf 893003) (lf 893003)) (node (lf 3211559) (lf 7010510426915794632724) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3326265) (lf 990900779605344276) (lf 286739)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 125358016593996) (lf 14698537163) (lf 14698537163)) (node (lf 2056395) (lf 1022418282294476848) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3375461) (lf 7674638252865355120666) (lf 13624270987)) (node (lf 131403519221903) (lf 117653516222492) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 1026932871938080844) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 891790796242665484) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 9060384796) (lf 990883188492779556) (lf 83572884127876)) (node (lf 65424767508503) (lf 1035922479140995116) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696388194831515674) (lf 1035953265466703968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130793) (lf 972874282441244684) (lf 16712130793) (lf 16712130793))) (node (node (lf 1564833) (lf 1026922978548154426) (lf 990910677626060856) (lf 1564833)) (node (lf 14161633475) (lf 13690830902) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1044959918052671508) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260681) (lf 7969786151448175050766) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7969714098252183502870) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 927837185984806940) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989769924) (lf 14630469716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16980517101) (lf 1022425979412856888) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 3457387) (lf 990896381961420826) (lf 13892722831)) (node (lf 11216124826914795126800) (lf 131948912312348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 9150621000632472748108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 972858889278226444) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 918828891043889196) (lf 6936804525309719674918) (lf 3825410069)) (node (lf 1531963) (lf 918829986595913774) (lf 1531963) (lf 1531963)) (node (lf 17114554583) (lf 124804636262412) (lf 17114554583) (lf 17114554583)) (node (lf 9187586568371679461560) (lf 972881979022753804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164750401552) (lf 14362386518) (lf 7674728344649111994430) (lf 10625756950164750401552)) (node (lf 1026932878649892996) (lf 1117005965339246646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 1022407285701640218) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195157) (lf 1044956069359321102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3440975) (lf 7969822184643240591382) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 139646432886812) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893197967) (lf 14630518874) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 1022424880303865918) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 3424633) (lf 7010555469509138186272) (lf 5436088337)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 9372081009808703979598) (lf 14430134423) (lf 14430134423)) (node (lf 8389566549) (lf 828746997589819404) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 918829990421299246) (lf 7010591507102250238000) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 11677728814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 15235514380) (lf 827491) (lf 827491)) (node (lf 16980484317) (lf 5682272792713718054926) (lf 16980484317) (lf 16980484317))) (node (node (lf 15369281699) (lf 16643981317) (lf 8560262136579375169606) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 1144039658134208566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1022418281220735008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178785) (lf 8559982885914686996500) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3211609) (lf 6125039693076896153626) (lf 1384581)) (node (lf 26941189349391) (lf 927853678659469340) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 138553766936676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 124809335406672) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 3473791) (lf 8560136014899087638560) (lf 10403094675)) (node (lf 12416491669) (lf 119858310889516) (lf 12416491669) (lf 12416491669)) (node (lf 103971162662587912732344344) (lf 1080990361923141716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 120957016735756) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 119855827861558) (lf 7674737344151785357360) (lf 15944730714125)) (node (lf 34638576148527) (lf 1116988373153251374) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 1022435872199081998) (lf 128108474179749) (lf 128108474179749)) (node (lf 17114833137) (lf 6493974567954688507918) (lf 17114833137) (lf 17114833137))) (node (node (lf 1035920284480454790) (lf 125353251864660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 139650460008506) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1022425978070679588) (lf 909355) (lf 909355)) (node (lf 3375405) (lf 7010555462912068419604) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1044956069761974292) (lf 1204357)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 8043708269824413548682) (lf 139651667968076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1130506872374657072) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 3506533) (lf 6936804518712649908250) (lf 24740957888523)) (node (lf 131403384938639) (lf 131948912214044) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 8412679180088710447180) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 675621309442588684) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 126450682527751) (lf 990888686051000356) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 9298122878036193493036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1117019159478976608) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 855785088431357964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819062927) (lf 1116994971095728186) (lf 7674701321951836094524) (lf 12819062927)) (node (lf 55531042054213) (lf 14630469686) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1022408384944848918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195149) (lf 990893082621181966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3162439) (lf 6936723451720333836310) (lf 565253)) (node (lf 11745452171) (lf 1026916379263352860) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815684) (lf 16107044948) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198697611) (lf 3408241) (lf 990906277566218266) (lf 113811198697611)) (node (lf 97318524526737) (lf 1080989262411497500) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104419557713788998) (lf 1135020364117213262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 720658405899026444) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 981879285827190828) (lf 8560118003799113007142) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1116988373153005614) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089179) (lf 124805710135308) (lf 2089179) (lf 2089179)) (node (lf 1007675) (lf 936857579513495564) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 1089632) (lf 990906279982137406) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 136347495596086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 1022420479841370138) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 7674521155976508391444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3342673) (lf 7305757412386998288406) (lf 335889)) (node (lf 103915460059301) (lf 13690830876) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 136354072559706) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 1044959920871243838) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 3219847) (lf 8560081971703559094304) (lf 14026940559)) (node (lf 1466531) (lf 11543167020) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 1117010363385823316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 936833390257324044) (lf 2040053) (lf 2040053))) (node (node (lf 10404369013426299748362) (lf 95666572099630) (lf 7231970450385677025328) (lf 10404369013426299748362)) (node (lf 33539064438813) (lf 136351119769646) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892579) (lf 1022399588314824718) (lf 1892579) (lf 1892579)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 1135043453861691446) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 1022425977802244128) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293473) (lf 6936696429023057936404) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1646737) (lf 3391835) (lf 7010483408616565243930) (lf 1646737)) (node (lf 34637770711055) (lf 1035940071326973980) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 138553901154406) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 124809335472216) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 8925921308) (lf 990896382364074016) (lf 12013723795)) (node (lf 16443023509) (lf 131952938975276) (lf 16443023509) (lf 16443023509)) (node (lf 136903762043081) (lf 1117024657037197396) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 120957285203980) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 131950321729590) (lf 990910677089189936) (lf 33537319477269)) (node (lf 1432213954964701230) (lf 9150548926545760272430) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9003074083391570215076) (lf 1022405086275698708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 139654890193136) (lf 7969714093854136991758) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 2751782949) (lf 139647037456468) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1080966172667183162) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178801) (lf 6936804515414115024916) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 7674692292762348781588) (lf 155653)) (node (lf 3825541157) (lf 1080983766396960858) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 9298239979323086733370) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 1130507971215212582) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 3318163) (lf 990882088310046746) (lf 1138699)) (node (lf 105015240155307) (lf 981897974504865820) (lf 105015240155307) (lf 105015240155307)) (node (lf 941365585509941392) (lf 138555109113976) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175177937) (lf 693632409685573644) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 1105948) (lf 7969930276531855818784) (lf 1220629)) (node (lf 1098981675118133396) (lf 8855355984270085161004) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1117012018962432152) (lf 9150611998930776129622) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1144050661371723990) (lf 972868784883023884) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12819112091) (lf 12483338298) (lf 7969840217733447778360) (lf 12819112091)) (node (lf 139650796044462) (lf 1080959575597514798) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 1130507970007253012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3416479) (lf 7305658328797149446158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3277117) (lf 7674539171474529533974) (lf 1597575)) (node (lf 1400875) (lf 11543085084) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 125358150811726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 972874283179769904) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 7010609509406131847194) (lf 81000834017453136196747268)) (node (lf 8781505959783715618958) (lf 1144031961552699420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 1026932871938179148) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 792714901499052044) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 138547525812252) (lf 7674701308757696561188) (lf 963853893275631750)) (node (lf 1405154423445192728) (lf 1144008871808598060) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224362949183415074970) (lf 9298240003512342544486) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 855787287454646284) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1564823) (lf 13825064967) (lf 8560172059089269456956) (lf 1564823)) (node (lf 112713432342723) (lf 16643981366) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 1022424877619511318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162383) (lf 990895281644470286) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3342663) (lf 6936768487716607623190) (lf 122887)) (node (lf 26941055131685) (lf 117653515976732) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551566) (lf 14362083414) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1022431477239513148) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 3391859) (lf 6936723457217891975200) (lf 2214731791)) (node (lf 132503030833297) (lf 1135033558256893980) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384967) (lf 1026933971449806926) (lf 14564384967) (lf 14564384967)) (node (lf 1728691) (lf 891795194289242124) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 95661135872005) (lf 990895283255083046) (lf 10805780629)) (node (lf 105016045559979) (lf 837765194645454894) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652608213198) (lf 138001460477964) (lf 139652608213198) (lf 139652608213198)) (node (lf 2072701) (lf 120960775290892) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 15435874309) (lf 7969930296323065118788) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 1117010363385823286) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 1022435873004388378) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293463) (lf 6493947549655459119124) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 7674701301061115166742) (lf 79791760605869320014184452)) (node (lf 846773498580123812) (lf 786460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192783) (lf 16107044960) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1044959921273897028) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3473789) (lf 990893083829141536) (lf 1204243)) (node (lf 12416606373) (lf 837764095133827116) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348809) (lf 126450683084884) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 792721498568917004) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373275) (lf 1089590) (lf 8560136023695180660784) (lf 14698373275)) (node (lf 1423205656064000028) (lf 8412634127599762243630) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 64328208785445) (lf 1022418280012775438) (lf 64328208785445) (lf 64328208785445)) (node (lf 14093884496544902529086) (lf 6493947546356924235790) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 113258758045774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 119859250413626) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 138003474546720) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309861) (lf 8560009907512451268628) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 7674701299961603538964) (lf 155659)) (node (lf 7046897705) (lf 139646433230853) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 117661435084876) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 3473761) (lf 990883187821690906) (lf 5033385995)) (node (lf 131403519221927) (lf 1080977167783411740) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823225868432) (lf 8412643151291691417676) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132506789224625) (lf 828740400519954444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 5637373957) (lf 8560262115688654241824) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 927836087681400876) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547387064394) (lf 8855464095949909688410) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 13872496543863466164280) (lf 855780690384781324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319063) (lf 102263507550266) (lf 990896383974686776) (lf 1319063)) (node (lf 14161584323) (lf 12482723894) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 1022435872601735188) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178761) (lf 6936768483318561112078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6936696430122569564182) (lf 1335443)) (node (lf 3959775243) (lf 1135001672419213340) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301387) (lf 138552290541646) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 1022421581366280248) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593089371192508422) (lf 3342697) (lf 8560136011600552755226) (lf 9961593089371192508422)) (node (lf 62125695672361) (lf 1080983764853276700) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623812) (lf 9150611993433217990732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 882786895388639244) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 11543085061) (lf 7010555472807673069606) (lf 3825410071)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 138553297944780) (lf 124807724097604) (lf 138553297944780) (lf 138553297944780)) (node (lf 16712016057) (lf 1044938474622779404) (lf 16712016057) (lf 16712016057))) (node (node (lf 53328528777241) (lf 688135) (lf 8560226102284798001212) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 1026932871938015286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 124809334931478) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293455) (lf 990900779202691086) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1171591) (lf 3457357) (lf 8560081966206000955414) (lf 1171591)) (node (lf 33538393350157) (lf 126450682740764) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 136353804124246) (lf 16040730831) (lf 16040730831)) (node (lf 7584210991) (lf 124809335242812) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 3252619) (lf 8560036935707285307424) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1144052852273938460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 9150621001731984375886) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 720660604922314764) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 11678031918) (lf 990906278371524646) (lf 14563942553)) (node (lf 105015911211163) (lf 11677630510) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 118753900298252) (lf 193520556703776) (lf 193520556703776)) (node (lf 1711436586065690684) (lf 6493920524759159963662) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10773348921001831055364) (lf 16107217008) (lf 7969930297422576746566) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 131948912312374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 1022407286104293408) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277083) (lf 7674539170375017906196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3473751) (lf 990906277297782806) (lf 1646727)) (node (lf 1062952877763674276) (lf 16643981340) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553310987325458780586000) (lf 126459138850916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 1044959921408114758) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570207763) (lf 3383707) (lf 7674692299359418548256) (lf 5570207763)) (node (lf 12013838485) (lf 113261241024556) (lf 12013838485) (lf 12013838485)) (node (lf 66526426865737) (lf 1080989262411497556) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 891800691847462924) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 8926167094) (lf 990896383437815856) (lf 18143888236565)) (node (lf 16980091053) (lf 963865983540953134) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 1022424877082640398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17114718399) (lf 7969687072256372719630) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338427555) (lf 1144027564110495822) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 131953878499386) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022418281489170468) (lf 892971) (lf 892971)) (node (lf 3227943) (lf 990883187419037716) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 7969930269934786052116) (lf 548883)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 131955086458956) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 846773493613166640) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 3391845) (lf 7969786158045244817434) (lf 11476885643)) (node (lf 105015105904807) (lf 6443139100) (lf 105015105904807) (lf 105015105904807)) (node (lf 5704933395) (lf 1035940071327039564) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 936826793187459084) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 117656804573212) (lf 8560036937906308562980) (lf 1237015)) (node (lf 34638307680295) (lf 1116987273641623596) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853203) (lf 1080989262411497568) (lf 14832853203) (lf 14832853203)) (node (lf 16712130777) (lf 120958090608652) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403111055) (lf 1026922978682372154) (lf 1044956072177893432) (lf 10403111055)) (node (lf 8338874188302428700867) (lf 13825065014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022401787874983958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293449) (lf 990888684574605326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3260741) (lf 990879889018322966) (lf 106501)) (node (lf 11611234443) (lf 963865983540641820) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 786516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 1022431476971077688) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198713999) (lf 3506539) (lf 7305793443383040573466) (lf 113811198713999)) (node (lf 11216124826914795094032) (lf 136347495694364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486509076) (lf 9298239989218691383372) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 120956211331084) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 94563637493767) (lf 7305739406784581795878) (lf 5972893717)) (node (lf 34638710399019) (lf 95663954509870) (lf 34638710399019) (lf 34638710399019)) (node (lf 1794263) (lf 124804904730636) (lf 1794263) (lf 1794263)) (node (lf 1024123) (lf 120959030247436) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455625232) (lf 14630469637) (lf 990899682912272446) (lf 1297089471455625232)) (node (lf 1630279) (lf 1135020364117164086) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 1022408385213284378) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3457359) (lf 990893083158052886) (lf 204805)) (node (lf 90673421238059478307651596) (lf 12482723868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 125358956118106) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 1022431477373730878) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 3449251) (lf 7674638256163890004000) (lf 5436219409)) (node (lf 3959873587) (lf 8412499018511429255212) (lf 3959873587) (lf 3959873587)) (node (lf 16577650887) (lf 1026938369496236116) (lf 16577650887) (lf 16577650887)) (node (lf 7852564565) (lf 846761396367736844) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738707979) (lf 95666437783598) (lf 990893084902883376) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 125356003328046) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 16846127116) (lf 843875) (lf 843875)) (node (lf 16980484285) (lf 5903633721598635327502) (lf 16980484285) (lf 16980484285))) (node (node (lf 11611218085) (lf 16644087928) (lf 8560262142076933308496) (lf 11611218085)) (node (lf 1646665) (lf 1117019159478976566) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1022420480244023328) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211553) (lf 6125039689778361270292) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3277145) (lf 6493974574551758274586) (lf 1646725)) (node (lf 34637904994343) (lf 112155823800348) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858317001) (lf 139653278580836) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992432) (lf 138003474939984) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 3506559) (lf 7305766425083811184672) (lf 12013707411)) (node (lf 16443187365) (lf 11543511084) (lf 16443187365) (lf 16443187365)) (node (lf 103972048106303450790821912) (lf 1117019159478976596) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798647) (lf 1044923081459761164) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 9060483126) (lf 7969885249331675054128) (lf 33537051025429)) (node (lf 69823216705591) (lf 1135002771931168814) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 124809334865934) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17114800369) (lf 6789122473134578204686) (lf 17114800369) (lf 17114800369))) (node (node (lf 1035923583082487942) (lf 125353386082388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 8855364999165921312826) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083)) (node (lf 3457325) (lf 7674638249566820237332) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 5903651740395191353366) (lf 1335429)) (node (lf 12416589993) (lf 1144040758250029158) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 13825114190) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1022421580829409328) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217805837) (lf 3359079) (lf 7010591495007622332442) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 136347495596060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 693635708220506124) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 126452897726492) (lf 8560081973902582349860) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 981879283209945132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 1135033558256894048) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775325369) (lf 891813885987192844) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269903) (lf 1144016568994218042) (lf 7969849227131725791292) (lf 1269903)) (node (lf 55531042086981) (lf 786486) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1022413882503069718) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244301) (lf 7010609502809062080526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3211591) (lf 7010510428015306260502) (lf 1220741)) (node (lf 12550758563) (lf 1035923578652311580) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 16643981396) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1022421581634715708) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892968591) (lf 3441009) (lf 990910675612794906) (lf 13892968591)) (node (lf 132503030849709) (lf 1117018059967332380) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788950) (lf 1144027563506171982) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 747680004065902604) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1026915281966759980) (lf 7010609516003201613862) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1135002771930923054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114521807) (lf 124806381305868) (lf 17114521807) (lf 17114521807)) (node (lf 2072827) (lf 972886377069330444) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 1106016) (lf 8560226103384309628990) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 138546787287094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1130507970409906202) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3375445) (lf 7674692293861860409366) (lf 598033)) (node (lf 103915728511141) (lf 13825064988) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 138553095848026) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1022425980218163268) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 3375485) (lf 6936804522011184791584) (lf 11879587985)) (node (lf 1466515) (lf 94563637575724) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 972862187813158924) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 1035923580867362862) (lf 7305757426680649449520) (lf 12550627475)) (node (lf 68723570860077) (lf 138550143057966) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 1022401787338113038) (lf 1859779) (lf 1859779)) (node (lf 1720444884832141422) (lf 7674521152677973508110) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 112162668904506) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 1022431475360464928) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178789) (lf 7010483405318030360596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384601) (lf 3440987) (lf 7674566195271317061658) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1080976068271767580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595473) (lf 139653412798566) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194321) (lf 1044959922616074328) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 102263507337244) (lf 990899680899006496) (lf 14161207443)) (node (lf 846777896962130068) (lf 136350985551916) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136903762043033) (lf 1144050653250650196) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 792724797103849484) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 136348368306230) (lf 1044956071641022512) (lf 33537319477261)) (node (lf 12819325103) (lf 9298122879135705120814) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1022408384810631188) (lf 1892455) (lf 1892455)) (node (lf 17047716088) (lf 990879888481452046) (lf 17047716088) (lf 17047716088))) (node (node (lf 3288670247) (lf 117656804655190) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 8855419042361449857082) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1022413883576811558) (lf 1958125) (lf 1958125)) (node (lf 3211569) (lf 7674674278363839266836) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 7969840197942238478356) (lf 548869)) (node (lf 7046766629) (lf 1144034161180262490) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 9372026955618059157562) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 1022424878693253158) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3375457) (lf 6494001596149522546714) (lf 1006739467)) (node (lf 97318524510351) (lf 113256140750876) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 139654620758136) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177905) (lf 720654007852449804) (lf 16175177905) (lf 16175177905))) (node (node (lf 46731190542357) (lf 112155286536199) (lf 990906277968871456) (lf 46731190542357)) (node (lf 1098981675520786580) (lf 9298077842039919706156) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1117012018962432152) (lf 9150621006130030886998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2039929) (lf 120957419438092) (lf 2039929) (lf 2039929))) (node (node (lf 1319067) (lf 12483354682) (lf 990895284463042616) (lf 1319067)) (node (lf 4765294659) (lf 1135002771931267118) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 1022424877485293588) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7674593210272011567118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3309885) (lf 990876590483390486) (lf 1204363)) (node (lf 3154485291) (lf 1035922479140667420) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 126457662455886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 124809335144496) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098436) (lf 3211625) (lf 7674692296060883664922) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 119853210615836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 1135019264605683788) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 828743699054886924) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 94566925910060) (lf 1044956070835716132) (lf 1253401)) (node (lf 11511308765289750265880) (lf 8855464070661142249516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766861) (lf 9372026979807314968678) (lf 139103053766861) (lf 139103053766861)) (node (lf 136905641238713) (lf 936852081955274764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1564815) (lf 13825531982) (lf 990900782289698876) (lf 1564815)) (node (lf 125907840311491) (lf 16912449590) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 1022425977131155478) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211535) (lf 7674701296663068655630) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3375437) (lf 7010555464011580047382) (lf 188423)) (node (lf 26941055131661) (lf 119852807667740) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 125358687682646) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 1130517868296405052) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 3424627) (lf 7010510433512864399392) (lf 3288473615)) (node (lf 797232803100295312) (lf 1117024657037197340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16577667287) (lf 1080977167783559246) (lf 16577667287) (lf 16577667287)) (node (lf 9224480056518695862450) (lf 936831191234035724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 95666437537838) (lf 7674701309857208188966) (lf 12416393365)) (node (lf 105016045559963) (lf 8412553062806469427246) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 124807723646988) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065756268) (lf 127558113624076) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1351717) (lf 15436128358) (lf 990906280384790596) (lf 1351717)) (node (lf 127008023044291) (lf 1135024762163740726) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 124809334964250) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326231) (lf 6789095454835348815892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3359063) (lf 7969849206241004863510) (lf 1187975)) (node (lf 8707709976289488486564) (lf 15301640220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 16643981408) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1022431477910601798) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3506557) (lf 8560118000500578123808) (lf 1543675923)) (node (lf 12416606357) (lf 8855274919476792344620) (lf 12416606357) (lf 12416606357)) (node (lf 66526963769431) (lf 138546787385428) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 828750296124751884) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 442375) (lf 7305766433879904206896) (lf 120409073868947)) (node (lf 12685107373) (lf 9150503890549486485550) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280644) (lf 1022420479036063758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2089207) (lf 6789095451536813932558) (lf 2089207) (lf 2089207))) (node (node (lf 88859811120682653817520134) (lf 981897977524863054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 12483035194) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1044959918857977888) (lf 909421) (lf 909421)) (node (lf 3326245) (lf 6494001592850987663380) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 7969849205141493235732) (lf 286731)) (node (lf 11342766245) (lf 139647037456480) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 119860458373196) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 124809335062566) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3490145) (lf 6936768489915630878746) (lf 10403045515)) (node (lf 105015240155279) (lf 1117005965339246620) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 846754799297871884) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182981046451145187332) (lf 8926167068) (lf 1044956070567280672) (lf 10182981046451145187332)) (node (lf 34638441930775) (lf 963864884029325356) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558312547387064346) (lf 9298239996915272777818) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 13872496543863466033208) (lf 882802288551657484) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112079) (lf 102263641767994) (lf 7969885253729721565240) (lf 12819112079)) (node (lf 13624729795) (lf 102261024309302) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 124809334915092) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211529) (lf 7010555459613533536270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7010483406417541988374) (lf 1597587)) (node (lf 11745468587) (lf 11677319196) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 139651802185806) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1130507972423172152) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 3359083) (lf 7674701303260138422298) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 125351037239324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544182333624451366932) (lf 9298185946023162839116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 891794094777597964) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 11543814188) (lf 990888686185218086) (lf 5972893719)) (node (lf 16711622809) (lf 837765192095285294) (lf 16711622809) (lf 16711622809)) (node (lf 16913244364) (lf 124804099325964) (lf 16913244364) (lf 16913244364)) (node (lf 16711884985) (lf 882809985133166604) (lf 16711884985) (lf 16711884985))) (node (node (lf 53328528777233) (lf 1106004) (lf 990910677894496316) (lf 53328528777233)) (node (lf 1026930679425286276) (lf 1117004865827602486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 1044959918186889238) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326223) (lf 990906276760911886) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3490125) (lf 6936804516513626652694) (lf 1237127)) (node (lf 33538124849165) (lf 131948911968284) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448463) (lf 138552827412566) (lf 14027448463) (lf 14027448463)) (node (lf 8523735143) (lf 138003474776124) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 3375481) (lf 6789194540624220913696) (lf 5435957261)) (node (lf 1080961229026295952) (lf 783720896786710572) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 9298239990318203011150) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 747682203089190924) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 11677319175) (lf 1044956070969933862) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 117659421818926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401054597152) (lf 124809065988108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675347516) (lf 7010429358823966933006) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342749859) (lf 16107044871) (lf 8560226107782356140102) (lf 11342749859)) (node (lf 8486466154191170060422) (lf 138546787385398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1022408385615937568) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 7969687075554907602964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187973) (lf 3490135) (lf 990910675344359446) (lf 1187973)) (node (lf 1062952877965025444) (lf 16912449564) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 101553901283135817486237712) (lf 131956697071716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 1022435876628267088) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 3408255) (lf 7969840204539308245024) (lf 1812127763)) (node (lf 12685090981) (lf 11543412780) (lf 12685090981) (lf 12685090981)) (node (lf 66526963769417) (lf 1117018059967332436) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 936836688792256524) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 9060384822) (lf 7674728336952530599984) (lf 18143888236557)) (node (lf 138551150198956) (lf 95663954755630) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644037) (lf 1022425976594284558) (lf 134705812644037) (lf 134705812644037)) (node (lf 2089151) (lf 990876589946519566) (lf 2089151) (lf 2089151))) (node (node (lf 783718705347707014) (lf 117656804573268) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 136351925076026) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022420480512458788) (lf 909411) (lf 909411)) (node (lf 3260711) (lf 6789194534027151147028) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 990906277163565076) (lf 548899)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 136353133035596) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 1022420481317765168) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 3424613) (lf 990888685379911706) (lf 13624369291)) (node (lf 96218744414351) (lf 125351037141020) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1117004865827668044) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 972855590743293964) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 125351036682247) (lf 6936768495413189017636) (lf 47832447000599)) (node (lf 34638307680279) (lf 963864884700430380) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853195) (lf 1135032458745249888) (lf 14832853195) (lf 14832853195)) (node (lf 16712130745) (lf 1044931877552914444) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819062935) (lf 1080966174076698682) (lf 7231979464182001549372) (lf 12819062935)) (node (lf 1613893) (lf 688182) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022405086409916438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 7010591488410552565774) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3293509) (lf 6936714444521079078934) (lf 172037)) (node (lf 11745452195) (lf 981880382318559260) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472298815690) (lf 15301640276) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175177901) (lf 1022435875017654328) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 3285391) (lf 990900780007997466) (lf 11745222795)) (node (lf 11216124826914660876304) (lf 138546787385372) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 963883575726997582) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1044916484389896204) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 94567060373548) (lf 7674674288259443916838) (lf 3825475609)) (node (lf 34638710399003) (lf 1035923578652377134) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114554575) (lf 124805307432972) (lf 17114554575) (lf 17114554575)) (node (lf 1040507) (lf 936856480001851404) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164750401552) (lf 14630821978) (lf 990900782423916606) (lf 10625756950164750401552)) (node (lf 47834058006599) (lf 117653516222518) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1022413882771505178) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598021) (lf 3244369) (lf 7010609507207108591638) (lf 598021)) (node (lf 97318390292645) (lf 981886979388424220) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165199) (lf 126458467762266) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 972881979761164350) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 3506553) (lf 7969786161343779700768) (lf 10805715087)) (node (lf 3959840787) (lf 9371729710346070769708) (lf 3959840787) (lf 3959840787)) (node (lf 14430036119) (lf 1035945568885194836) (lf 14430036119) (lf 14430036119)) (node (lf 16980582645) (lf 855768595756695564) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224881745549475850) (lf 95666572001326) (lf 8560118009296671146032) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 126455514972206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811075) (lf 127558583386124) (lf 811075) (lf 811075)) (node (lf 16980353213) (lf 6124994650483552600078) (lf 16980353213) (lf 16980353213))) (node (node (lf 15369314469) (lf 16912449541) (lf 1044956073788506192) (lf 15369314469)) (node (lf 4899528773) (lf 1135033558256894006) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1022421579755667488) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244321) (lf 6493974571253223391252) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3342681) (lf 6789122479731647971354) (lf 1253521)) (node (lf 26941189316623) (lf 112156629106716) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595533) (lf 131956831289446) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 1044959922079203408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 3539327) (lf 7674701306558673305632) (lf 14161191059)) (node (lf 16443187349) (lf 125355869110316) (lf 16443187349) (lf 16443187349)) (node (lf 103972048137830297584074776) (lf 1135033558256894036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 882795691481792524) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 125353251864630) (lf 990906279042613296) (lf 33537051025421)) (node (lf 69823216705583) (lf 1144009971320127534) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 1044959917650018318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 16980582641) (lf 6936696425724523053070) (lf 16980582641) (lf 16980582641))) (node (node (lf 1035923583015338118) (lf 136348368306260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 963872580610719802) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1022435873675477028) (lf 811051) (lf 811051)) (node (lf 3457327) (lf 7969786154746709934100) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 6125012669280108625942) (lf 1597573)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 117661569302606) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 1130507971886301232) (lf 8389533805) (lf 8389533805))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 7674674281662374150170) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 139646433132572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 720657306387382284) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 131950455947292) (lf 990893084097576996) (lf 10256777044238889312262)) (node (lf 1515577) (lf 8412697176895033917484) (lf 1515577) (lf 1515577)) (node (lf 14698569931) (lf 1144050653250650208) (lf 14698569931) (lf 14698569931)) (node (lf 16712114409) (lf 936849882931986444) (lf 16712114409) (lf 16712114409))) (node (node (lf 1564827) (lf 13691297868) (lf 990896384243122236) (lf 1564827)) (node (lf 97926090784102505085681668) (lf 15301640246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1022418280549646358) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 7305757407988951777294) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3227975) (lf 7305658333195195957270) (lf 1351813)) (node (lf 12550758539) (lf 1080959575597105180) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 16912449620) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 1130507972691607612) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 1044956070164627482) (lf 7600842263877932630150)) (node (lf 132503030849705) (lf 1144039658134208540) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511405016791359471638) (lf 8855401038958056620110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 828744798566531084) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 1035922481355735084) (lf 7305757421183091310630) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 1144009971319881774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1761487) (lf 124806918242316) (lf 1761487) (lf 1761487)) (node (lf 2089211) (lf 120959567183884) (lf 2089211) (lf 2089211))) (node (node (lf 11476967587) (lf 15301640197) (lf 990910678028714046) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 139646433132598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1022424877887946778) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211543) (lf 990874391325884436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3391829) (lf 7969840199041750106134) (lf 335897)) (node (lf 130304007577765) (lf 688156) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 139652607492186) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 1022431477776384068) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 3391869) (lf 7010591498306157215776) (lf 14027071633)) (node (lf 12550824099) (lf 94564442882092) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1144031961552699476) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072821) (lf 120956614033420) (lf 2072821) (lf 2072821))) (node (node (lf 14698111123) (lf 102263507337270) (lf 7674692308155511570480) (lf 14698111123)) (node (lf 68723570860061) (lf 139649654702126) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859747) (lf 1022405085873045518) (lf 1859747) (lf 1859747)) (node (lf 14093884496544902529086) (lf 990874390923231246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239724216359) (lf 17046741118) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 113262180548666) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 972865487086747680) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195173) (lf 7674566191972782178324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3473755) (lf 7969714100451206758426) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1117004865827602460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 136355548954736) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194289) (lf 127558584336488) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 229381) (lf 7674737335355692335136) (lf 12013756563)) (node (lf 1098981675520901284) (lf 138550008840236) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136354006221000) (lf 8412697199984778100822) (lf 136354006221000) (lf 136354006221000)) (node (lf 17114783975) (lf 846767993437601804) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 139646903238710) (lf 7010609525898806263864) (lf 33537050976269)) (node (lf 140200551866543) (lf 8412697177994545545262) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1022418280415428628) (lf 57731273252903) (lf 57731273252903)) (node (lf 17047716080) (lf 8560009904213916385294) (lf 17047716080) (lf 17047716080))) (node (node (lf 3825541159) (lf 1026938369496236039) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1135009369001033786) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 1022418281623388198) (lf 1941731) (lf 1941731)) (node (lf 3244337) (lf 990893083023835156) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 990895282047123476) (lf 90119)) (node (lf 3825606697) (lf 138546787385349) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 113263388508236) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 1022425978204897318) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 3408225) (lf 6936723453919357091866) (lf 1812045835)) (node (lf 105015240155303) (lf 1026933971449659420) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823360118928) (lf 139654889193596) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175145169) (lf 747675606019325964) (lf 16175145169) (lf 16175145169))) (node (node (lf 10182728842672787832836) (lf 112159246352412) (lf 8560226086891635212320) (lf 10182728842672787832836)) (node (lf 34638441930803) (lf 927836086876094508) (lf 34638441930803) (lf 34638441930803)) (node (lf 136354006106264) (lf 9372062999808240975958) (lf 136354006106264) (lf 136354006106264)) (node (lf 66527500640313) (lf 828759092217905164) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805764239) (lf 918836587491065914) (lf 7674701319752812838968) (lf 10805764239)) (node (lf 13356277955) (lf 1144009971320225838) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1022425976996937748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 7969741115451901263886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3277119) (lf 6125039690877872898070) (lf 1335435)) (node (lf 3959791659) (lf 1080958476085461020) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 131955220676686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 3228009) (lf 7969840201240773361690) (lf 1171471)) (node (lf 1450033) (lf 1026940568519524380) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8486529206778466173004) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 846758097832804364) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 6789194543922755797030) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 8855473077860397006892) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832845004) (lf 9372081023002843512934) (lf 14832845004) (lf 14832845004)) (node (lf 136905641107641) (lf 972880879511109644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771900466610318) (lf 688133) (lf 7969930291925018607676) (lf 855771900466610318)) (node (lf 125907840344261) (lf 17046683702) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1022431474689376278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244303) (lf 7969849201842958352398) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3391821) (lf 7969786155846221561878) (lf 319495)) (node (lf 33538393350181) (lf 6442893340) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448519) (lf 126458199326806) (lf 14027448519) (lf 14027448519)) (node (lf 8523751535) (lf 972880880249536572) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 3506547) (lf 7969741125347505913888) (lf 5435957263)) (node (lf 1080961229026328744) (lf 1135039055815114780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384919) (lf 1135020364117311566) (lf 14564384919) (lf 14564384919)) (node (lf 2007157) (lf 972859988789870604) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 7969849215037097885734) (lf 14563877013)) (node (lf 103916399648923) (lf 112161863598126) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556769360) (lf 124807857881100) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050675347516) (lf 5903624714399380570126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773096719422698307588) (lf 15436144742) (lf 8560226106682844512324) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 1080983764853276726) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 138003474497562) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162395) (lf 6936669407425293664276) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3408215) (lf 990896381692985366) (lf 1253511)) (node (lf 1062946280693907620) (lf 15435874332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 16912449632) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 1022435875957178438) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 3539325) (lf 7010609512704666730528) (lf 1812111379)) (node (lf 12685041829) (lf 9371783753541599313964) (lf 12685041829) (lf 12685041829)) (node (lf 53332287348761) (lf 139646433230932) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 846764694902669324) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868939) (lf 1105974) (lf 7674701315354766327856) (lf 120409073868939)) (node (lf 16980091067) (lf 927837187193028654) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 1022421578547707918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17114783935) (lf 6936669404126758780942) (lf 17114783935) (lf 17114783935))) (node (node (lf 88859811120685952419553286) (lf 1026933971449659399) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 125356808634426) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1022408385884373028) (lf 893027) (lf 893027)) (node (lf 3162407) (lf 6936723450620822208532) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 990896381558767636) (lf 548875)) (node (lf 11879653543) (lf 1035953267547095140) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 13690994764) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 1044959919260631078) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3514795) (lf 7010555466210603302938) (lf 11476787339)) (node (lf 131404458762415) (lf 1144027563506122780) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 112156629172300) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 855761998686830604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268876947) (lf 5637373959) (lf 7010510435711887654948) (lf 10268876947)) (node (lf 31339772698647) (lf 94564443127852) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558312547386998810) (lf 9372026973210245202010) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 13872496542763149099064) (lf 936845484885409804) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1319055) (lf 981886982408585274) (lf 990906279579484216) (lf 1319055)) (node (lf 14161600707) (lf 1080966172666970166) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 138003474448404) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227913) (lf 7674638246268285353998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3195205) (lf 7674566193072293806102) (lf 1597603)) (node (lf 11611234467) (lf 918829986595848220) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 14362001492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 1022424879901212728) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593105863934074886) (lf 3391851) (lf 7969849208440028119066) (lf 9961593105863934074886)) (node (lf 91882494582086001678942224) (lf 126450683084828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623764) (lf 8855473095452583051340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 936830091722391564) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 11543830572) (lf 8560081975002093977638) (lf 2214797333)) (node (lf 136351858360472) (lf 11677384750) (lf 136351858360472) (lf 136351858360472)) (node (lf 14698602703) (lf 124804502028300) (lf 14698602703) (lf 14698602703)) (node (lf 136904835801273) (lf 936853181466918924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297054836503805968) (lf 14362001413) (lf 1044956072446328892) (lf 1297054836503805968)) (node (lf 1026932878448541828) (lf 1080977167783411766) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 1022405086678351898) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 990910674807488526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3408207) (lf 7674674279463350894614) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 138546787041308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 139652339056726) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 1044959920737026108) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 3408249) (lf 6936768493214165762080) (lf 3288604689)) (node (lf 1080961228892078224) (lf 6862972516317008347180) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134471) (lf 9372026966613175435342) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 792718200033984524) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 11678048302) (lf 6936804530807277813808) (lf 1269787)) (node (lf 9224227824150620029082) (lf 119858445107246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 118755510910988) (lf 1859683) (lf 1859683)) (node (lf 16980549821) (lf 990873291411587086) (lf 16980549821) (lf 16980549821))) (node (node (lf 11611185315) (lf 16107233392) (lf 990910678565584966) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 139646433230902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388489) (lf 1022413883174158368) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440925) (lf 990876590349172756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1253509) (lf 3178841) (lf 1044956069896192022) (lf 1253509)) (node (lf 1433647) (lf 17046683676) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 136354743648356) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 120960238510160) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3441023) (lf 990895282852429856) (lf 10134659219)) (node (lf 12685090965) (lf 117659287601196) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769369) (lf 1144039658134208596) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800631) (lf 972865486348091404) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 117656804573238) (lf 8560172052492199690288) (lf 33537319477275)) (node (lf 1564735) (lf 1026916379263664174) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 1022431474152505358) (lf 134705812644005) (lf 134705812644005)) (node (lf 17114833145) (lf 6125039686479826386958) (lf 17114833145) (lf 17114833145))) (node (node (lf 8486285992611741450374) (lf 119855827861588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1022424878559035428) (lf 909387) (lf 909387)) (node (lf 3309863) (lf 6936768486617095995412) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 990910675210141716) (lf 1138821)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 138552156323916) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 846773495223779376) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 909820593553129611) (lf 3457381) (lf 8560081968405024210970) (lf 909820593553129611)) (node (lf 105015105872015) (lf 126450682986524) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 1144026463994544204) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 120955808628748) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 125353386082332) (lf 7010555471708161441828) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 9150548925446248644652) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853147) (lf 1080990361923141728) (lf 14832853147) (lf 14832853147)) (node (lf 136905775456473) (lf 846777889042399244) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269911) (lf 1080966174210916410) (lf 7305766440476973973564) (lf 1269911)) (node (lf 55530505183301) (lf 14362001462) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1022407285433204758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178765) (lf 7674674275065304383502) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3342661) (lf 7674584207470803320854) (lf 303109)) (node (lf 12550791339) (lf 95663954444316) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464516) (lf 15435874388) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484325) (lf 124809335210040) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3375473) (lf 7969930273233320935450) (lf 13892706443)) (node (lf 97318524526761) (lf 1035953265466703900) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 1117005965339295822) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 693636807732150284) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 963864887317676076) (lf 990893084231794726) (lf 5972959257)) (node (lf 33539064487963) (lf 1080959575597170734) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794255) (lf 124805575901196) (lf 1794255) (lf 1794255)) (node (lf 1007707) (lf 1044942872669356044) (lf 1007707) (lf 1007707))) (node (node (lf 10805772432) (lf 786437) (lf 7969930293024530235454) (lf 10805772432)) (node (lf 56630687948871) (lf 6443139126) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1022418280818081818) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293461) (lf 7010438369321756573716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3260753) (lf 7231970436092025864214) (lf 204817)) (node (lf 103915728511147) (lf 1080966172666970140) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714383) (lf 131956025983066) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 124809335259198) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 3187075) (lf 990888685782564896) (lf 11879456911)) (node (lf 1532083) (lf 837764092583657516) (lf 1532083) (lf 1532083)) (node (lf 16577650839) (lf 1080981565829988436) (lf 16577650839) (lf 16577650839)) (node (lf 16712114405) (lf 891797393312530444) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368996933625331722) (lf 963865986829303854) (lf 7010609521500759752752) (lf 10404368996933625331722)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 1022398488803180558) (lf 1876195) (lf 1876195)) (node (lf 9335178535360133824700) (lf 6936651389728249266190) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369347237) (lf 16912523388) (lf 1044956074325377112) (lf 15369347237)) (node (lf 5436416071) (lf 1135039055815114806) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 1022424878290599968) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277089) (lf 6789122476433113088020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3359067) (lf 6936696432321592819738) (lf 1384593)) (node (lf 34637904994319) (lf 1026932871938015260) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858316945) (lf 136354877866086) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194345) (lf 120960775381080) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403111059) (lf 1105925) (lf 7969849211738563002400) (lf 10403111059)) (node (lf 12684927125) (lf 126455380754476) (lf 12684927125) (lf 12684927125)) (node (lf 103972048137830297449857048) (lf 1144040757645852756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 936838887815544844) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 126452897726518) (lf 8560226095687728234544) (lf 18143888187405)) (node (lf 69823216672815) (lf 8412679163596036030510) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 1022401787740766228) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 139654890193136) (lf 7674566188674247294990) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 1384489) (lf 136347495596039) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 102261024522298) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 124809335046180) (lf 614443) (lf 614443)) (node (lf 3522863) (lf 990888684977258516) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 6936669408524805292054) (lf 1138823)) (node (lf 15637881001) (lf 1144050653720461432) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 119860592590926) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1022424879364341808) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 7969822186842263846938) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 1035945568885194780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 9150548943038434689100) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 738671705165299724) (lf 811091) (lf 811091))) (node (node (lf 10268893331) (lf 136347495137287) (lf 7010609514903689986084) (lf 10268893331)) (node (lf 66524279136297) (lf 1080958476085887020) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698569883) (lf 1144052852273938528) (lf 14698569883) (lf 14698569883)) (node (lf 16712114393) (lf 972878680487821324) (lf 16712114393) (lf 16712114393))) (node (node (lf 12819030159) (lf 13825064965) (lf 8560145037491505184828) (lf 12819030159)) (node (lf 97926681079912863791333380) (lf 15435874358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022420479572934678) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293453) (lf 7674692289463813898254) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3260743) (lf 7674593214670058078230) (lf 1613957)) (node (lf 6862972516324592599178) (lf 442396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 17046683732) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 1022424880169648188) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 3482023) (lf 990882088712699936) (lf 1187857)) (node (lf 132503030849681) (lf 1080990361923141660) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384979) (lf 9150548944137946316878) (lf 14564384979) (lf 14564384979)) (node (lf 1859795) (lf 846759197344448524) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1080958476085460999) (lf 7674692302657953431590) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 102266258800686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2089175) (lf 124807186710540) (lf 2089175) (lf 2089175)) (node (lf 2056411) (lf 972891874627551244) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 15301910628) (lf 7674737355146901635140) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 117654187327542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205487591464) (lf 1022425977399590938) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227927) (lf 5903651739295679725588) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3424597) (lf 990895282181341206) (lf 598041)) (node (lf 130304812916909) (lf 14362001436) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 15301640288) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 1022435875822960708) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 3416479) (lf 7674674284960909033504) (lf 14027202705)) (node (lf 12550824083) (lf 1144008871808253996) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1135026961187029076) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007269) (lf 1044919782924828684) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 102263641554998) (lf 7969840213335401267248) (lf 12550627467)) (node (lf 68723570745373) (lf 7600977388355065577518) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 1022408384407977998) (lf 1876069) (lf 1876069)) (node (lf 1720444884832141374) (lf 5903651735997144842254) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 56628540203047) (lf 17046683655) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 12482936890) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 1022435873407041568) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 7969714097152671875092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3490139) (lf 990879889286758426) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 1144026463994478620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579089) (lf 138554572243056) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177961) (lf 666610811518697484) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 1089564) (lf 7969885240535582031904) (lf 14161240211)) (node (lf 1098981675520901268) (lf 139649520484396) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 119311374549144) (lf 1135024762163822678) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 855775192826560524) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020865789331144716) (lf 139647037456438) (lf 7305757431078695960632) (lf 10478020865789331144716)) (node (lf 17114325179) (lf 8855419035764380090414) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1022420479438716948) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17047683312) (lf 990882087504740366) (lf 17047683312) (lf 17047683312))) (node (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1144016568389992506) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1022420480646676518) (lf 2056429) (lf 2056429)) (node (lf 3309873) (lf 8560117993903508357140) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p39712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22142a34845908a107a2b9c5570dae17342b94897917e225a997c857116a1f5a3c7c8cb0f1e018a237c46f260b4c14031530b80c64c2c0e3532d912a234c470532b861e07f492a5329850e07ba437c86f0f77235c3dd531782924c5a461c8df11861a9298dc0630f1e232c3fe82b290e306c498d87be8f6321c43ccc8d90f61134e3cc84d305694c9e98c878ca64b1f540da532381ca0462990c80b0ff920064698800a63f0bb413348c591a62314352531d8fa21e8e46b87a2a637232c3ea5315a62a2fba3b1c6eb0c9a11641d98763113e15fa435c6f1097221ac2bf531991b21e6298bc0db01014c561b98ba4a627037404053118f3223643de530f90b612ba986c06303924c2e3ee878c8f23018c3c88872a61304dc2a2930780c611c4982c78f11962152981c41d18214c063a0836c942f012c15247df91961f7a50aca15142e020297fc0d901014bf60a6808090ff1bb424a850d10fe223c40d88f3067a17c43b152fb98e218ac57a52f9844e0d6c19e52f785764bd632f82a0a5e7478c36885e90e894bc624c838f07914bbe10081c6a5db4b3c29186170942127c119822f00614bae16f82dd25254ba640e882d11014b9e39c83732569481e903887690d3234c43452e581be0202971c82d1039200e40188a1917e2282932c73906e64992474c3c70b251d7647488130d3b1cd43ae869d06714b864438548a5bf483446d52dd854e0a7296dc4950a154b6606f848b25af01fc1674847908e4b5646f8886a4d7154c93552d3849a3c2a968c6eb0c9a1d6a967c60d0d7e148a95dc3b70afd223644692baa59b18b404d9204a52b11d422c51df8e8247741a991df05ba0b7c94a52cb8c621dfa3e3c8d70f8d4b263eb92c78f22018a8eec7410c2a08ec11e91dc9017232c405480f9106203a962c49509754b0e2c685de8f131e243ad52c18c8e1d6a458c8b10bf1499e31a841125611e0e3c188dc90f3117c33a47898e6e23a447687890f06236c43c92670bd21d2a95fc2370c2d4af64758876a5771cdc287850d0bde4a223b0c7350ec14ae6443854aa56f194c3b052b58dde1d7a446c73311d223b43c4878311b621e495a47858f0a2232929c06324a60ca295ac50f0a1a17a434a8744a54b191c377875a8a03137425d44fd8c564a943ad42cb89fa01f428042c7859601dc16352b38caa1cd437783770eb94ac632e8616a55f104c2078030a55b1cd43a292ab8fee4aa639a86eb0c9a1d722c1c5530b054a9e203927aa54b1fdc3a552a3842608342ba52a18ab215740f7474d8e9a22b62fc88db11d622b294fc78510fd4a7646d878910ee23a48fb529b880a194c39a86910d2a1d6c243850aa533237c43c5295882e4a5294bc09502ca4a5620a8030a52710342048030a5231d6c243c48710f14a3e04a839101fe00c2946c3690c7e0992945c59f0b01227e44f88eea5131a6c3ad52878ab6157401852858dda1d6a941c8e3109722fc42552818ce649fe46e88df117149f68f088b6a4f7190491852798c8e49de39a875ca4eb155c36d86370ae949ce05d823706f60a82938c23705411fde92e88e88f0f1e1c3fb489f91a6227a937c22904f549b611282a904f522be45785f8a4d70edc2c1486b914222fc435525b8ec6496c13d52698bf221f445f88b0a4cf1cdc28586950e914996169833884e317ac2fb867504e2110a931c22905a60d02930c48f09711d6e39a875a908b21dc4758844a4bf21dc92ec8eb11b51fd645f87f4a4b71fd445f88f0a4b307b433281f0a4af013c0f6866524394956193806324a720343c8c8b50f210c161c383ca85f70bec3578304a4a3036c0db524f809e083c14381eca49b1ec446c87d2a49703240d7524981ea03cc362524785ae0d32922c4bf098a1b12881d0fd21fe0f5c881510b81fe147c2515107a20e442c1f29102a20f0f9c1f19106a1fb0f641f190fca48700ec0a280808b1f15642c78616a48306ec0ec86df05fd48fe0dd81d8a47b0bfc17d86d90dbe08642ef523b80a20e3420383c8a473155c2ad83aaa46f083c1068264a46b113c1c683c8a467476c91983cf079a111c1c3842ea4670fa41f5842ea3b7113c8ed52318e8208c430b522f840e0c8a916c5210c2d48ae11686412453102c30b44d391b21fea267c4d3099e1b12913c3eb088e1222912c05107de0202911c32f0db20c0a910c72b0d120cbc03e85e0a43f0fe439586870bc11f7646c87dca43b083402781bb03e13c1e06d8f06a437013c10781f2800f003c003800100c60ee43c5883991ae20e290cc78911b61d3290bc3f90101485603a84fea42721342fc87851165484624784dd0971483e0ae8161006148364758812a4171cd416986ef068247c43ae5209a3ea151a903c8eb1109121e3c188ec8903120403c8486a40b11742008424a40711742a5520181760a8240ac735102a206c3c1878511da21fc3ad85ef0a1d47fe16b8302a3fb13742a351fb8aae15ca8fcc73f0816148a8fbc7350ca610143ad869b0a1547d68f08884a3e70e9401851f191da47be46f8814a3db11742a351eb87ea17828f4c73510ee21e43c4878311b623b43a285e50eb5479e274870c915f237c45751e585a60cfa8f1c7370922142a8f0c8eb11d1477e29186c306a54776291849f094200c28edc38d07a1476620083b70881176e03a807b059d17662ec807f0bb5) (q (ReplayFast.packedGroup 6 0x4f262f7875aa78f0ecc25c53c58b3a0ecc2c953c3a53e14329dcc5930b3217ec33292a3277207b29e0c793110616ea9dfc7f70e8d4ef63328592a777218c47253b9837615d29dbc38707914ed69bc845d266b4cd447253b38e8e4b7c19d53b18c4a1374369848f073612ac20f8861909621829d7c6610dfa0fb41fd8592a75b084c0f653ab838207b29d4d29f11e64b429d3d2990a154e961ce882b00c5223e44788cc874f18e41d391faa747230c47653a1846e0a929cfc31d05f94df631b937ca5f30e6c97c539d8f06233a3a6c4010e994e6e36585a10e154e6626e92e1a70a4b829cbc2a1054608d40f85395897221a443d53938bd21d1a9c8c7ff0f254e3e0ff878ea71b08dc1a652db8c4a4b6a97cd2f924b94e2e0eb82fca713497c3a353878c561d1a9c2d2990f0648829c1c63723f54e0608d937f8f761e2a9bec6db23f54dee9038548a6f318a43a25377a4be1d22475c45d11d54dd6314933326e7497c3a2537190a621f29b7c4e90a8d4cd63c28546a6671254994c4030a151d36399822906ba1d32991c21d0bb94c5e202850aa5f312ac42f887aa5e71b342748708a5df1e4c3ff82b4a5db035404052db8736159295dc4e50e11214642892b590d212e2936c3870799498e26f8708a4bb100c8f147638e6a1d8a92dc0332665490639f92ec84e3195c13852338e6a496a435c55310d513f639984fc90ff1ce443f52218e664bca905c03d2481479637892baa3b30144919510b84364882769c373241523ae32791d891bf1d0499a48d982f23b4a46bc0452645234e027932891a3086c98b48cb8e6a4972464c73925f1231e39b92da918300dc97748bf8c9649b245ec37124c522d639a92b4914f12fc885433d8e720cf22b2c5510ac9041e01a81068aff154c2bf41c9806e07220e5c0370395071e01b81c6873f00e41cf439d80720e721d0c0390741028601980a0814700cc051409d8066027204fc033013d029601980a48237011408d4119808a046208ec0450239045e0228116821700d408540a9808602a2056c043015902ae02180aa815f010c05741e3808e078a0f2c04703c9078602381e0821b00d408641e7808e079a084c0350211226e39c91e4877701241dd43bd80920ef21dcc04907710efe02483be8ebf1cd43af45818aa6160242ec8df10b9224e46f88928f2b23ac3ca488f91d6226a432c8eb10c920ce45a88328fdb22d43f647e1916a1f823cec8b50f391ea645a87a890af22d442b483f916a20fa41ec8cb114d20c646588308fd7232c3f547bf91961efa3d9c8cb0f6520b6465883c900b20b4402486d911e21b2431c88f10c52136447884c916322fc45848ab917e22f244ac8d311a1217e469885e906f234c44a482b905620da454c82b115521d6415887490b320ac42c48439056210a441c883115120a64418828904b220c41247ff91061ffa3f7c8830fdd1f8e44187e2905f2364417481f91b2207a3f3c8d70fcd1a9646486a49167231c352479591821a922fcc8b30bf1018e3ca80628f271e4c031478d8f1a018a3c5c78b00c5207640e882d11ea49da945c6450aa64a2a95bc735256d0ce639c833886831ce41a0433b8e720cea19fc739067d1d1639987448e971ccc3a5450f8e6e143a285c7370a15143639b850c8a231cdc28845678aa2159a2b4c5510ad115ae2a8856aa663156499852f180a24bc297bc22d25ed495e1069256a4b3013c92c52a38aae4a8a182c05106094a36118928ca4e719a4939536d8ca64a12923c741248d476e02891daa46b014491a523f841a48fa90fc21f243d07b602781ec83df013c0f741f1809e07c20fac04f03e90f3602883cc87a301441e843cb80a20f2a1e4c05107910f3e02883ce83e7013c0f941d9807a07621aac74106a9148e39f8522838715740e143938ab60e4a088c03b022102f602580bc8b3715642cd4123809a048a2bac5570ae915de2ab85768b3315642cc45978ab2165a2cac5590b29164e2ac8592875700fc1d543a9807e0ea21d7c03f075d0eb601f83ac876300fc1d8434d8e820d321a7c741069d0d463a0835086a71d041a945798aae15e23abc73b0ead15ce3178572a67718d499d52cf8e7e4b3a950c04f254148e601f92388123024430b536b80c6041c3cc878ca6d331fc5ad82a915f94d9e1e6855b071e1b129b2c6c502024d829b1c60f047a08ec362849b8936127401853618c1e183404b9286a6bf44a48a7830f20854d76025804f053d23a637d865d0ab2171c474535ba1f6158485f53599e66403c0bb90f8a6af052c0db535582d605dc76e48138e66204a9a9d2d126a34784448534f8aa619443799350a5ab188c367822906ea4d3a46ed2d511b94d460ef8580a69f195490cc73324314d3636786230e8f1ccc3a353438ab24d0a3f9c8bf0fe54d2e20291e2a69305c46d75347807600f436c91fea68b41cc7ea81711dc505563e381548e931ccc3a45071a0e23b840b88fd2a687171c37c9330a683095c30b533f83b60a9c13d525d892a143290cc7470ebb49743ae5195a32a467a429c8bf10a546562b09194a0ef3b4c773817120ed3b4e0b581771da5204e90c8812a5571ccc9558746a67b1ce4114837106714cee01e82bb045a099a99cc7f510314cde0fc8e0ea64f4c9c0315335850a0a341aa533380c64c9c05253318cb2165243bc87711d6) (ReplayFast.packedGroup 6 0x1394abfc745273a1c22abec02b03d916a610285a8aaf7147c8ef55798f1e4c92abbc5af0e1155d61ca8564aae747849685549aa92159aab8c215058955be06582ad013a4c643fd556d8e12223c2bf556ba4ee17c419c5569912a22eaab3c0ff094555963808592aac7225c43e4899909a2262ab0c3f50761557e2e28730aabb0edc9b688f110a61102aadc395083d556698b9557a53e23943a555558c8e187c2328670aa3f16741538672a7bb087c1974b418c3a4f745a0539f91e223bc44b88950ace1c2c0e2939e96831874a8f874b0e8a0d743688b40aaa71adc17e5543aa8623c2a8fc61d2a3e0d5c3a5555185ae47fc17e81450221547e30e874b0e8a0d7c363869115a218743238231248e0dbc93b88f11156547c2ce8673054e2d4caa7c1d70c760992a8fd51f03ae2d4aa8fd51f16a5553644988b8a96352c4477554b8b5e1592aa4c893119d551e8f09276aa8b0d743a55543915619caaa0c6b50e6154fe1ae8a2caa7b47d43ad553ba4fa1d6aa0dc63b283550e63a09438aa7349f433855378da21d12a9ac0f901f61c5e39187170d8954ce9249520aa63048ca97c0fb01f21b12a96c4070cd253f2009c013001610f405583b910861eb2a95c0c7013e1e6c416843d077154a6a8e878aaa4f129c072810a887317ec3048432886310e43008430aa4b0b7411d8352aa47041c191880f0f6d54860a1811083c715f40f1551f8c7615d2a8ec7bb022d546e01980cd0f1513262c484c9079954560648033008a03943c687992a29546630186150869545e0bb80a4aa2b05dc084551381ce05ac08455118dbe15e23e2c8430f891f6e2538385073916c63c987ff055d16a60238037037216a40f187e70fb61e2c2d881c8aa1f0e74a86c82b0f41542e06f848aa8c701eca315509822e00440f05507829206daa82c1ff24b5540e0a5930d2a0301e40db54ff8bf6182421a4b17962e13a42728b0c962f2c4c26e8b16a9fb1904a20530d829614122d4c0370b52167c98654fb8f76235aa7cc07f00ee1222a7bc0db059a01ec0db54f58222141ca79c6d924914a0630e9280a9e30f6c3c754ef81be1224a76c07f059953ae300861504c953a631f94e78dba1d5aa72c203006e011409592c6a9c704cc07284b7023553863d987a6a9bf03f436254dd81ca042217cc2f92491536e10681eca9b3041c005809ca9af12d427f54d581e20442a69c5710759534622394cf89aa0f223f1c7e30f6d533618781b903c9532e1c3926d0b8a0eb2a64c0850156027c3d2d3190f4951d608394750231531e0df807b03da019c037823905b600c2056c08501595316076815702321efc3e454c389860f223e3c56d07591e5e043809d02ae1f1c3cb469d8e725304458881911e21a72a60c6990d4252fe93b94bda3e20ce2940d2810e8951ce9579472a977085c0ec54b98252529c07687a70f7e0462a5bd2c700c61f04421811b00260ee2a5ac3e30a8a034423754b381760e0aa58c8950e15337e24a848f19bd52be37384e5097152b62f29276a9571e5446654a9818a030c86954a7811202aaa52c0d1018e3dc2a51c7bf022d52861f18e74a93f0514181549d8aae156c21983e90759526e7338e0b0afa39eaa4cc5370a51525e3c988830b81523e03b948ea92b435ca49d1790a8a45d2a48c1010061523e03a832ea91b01f4197526d87d249b2a45c6eb25524e6ca44c89511dd521e0dc81c6a90b47ec1d3926c851b0a3406b82c4a9071b3c956548198261174613547f86be51f6315874aa8f71d0416b86d906a6183c362547984620d42a16c6d1285951de24784aea5db4bb415054758f321ef2a39c6630c2d51c632a9276a8df0b5c1aa546d88ba3272a35c7850a9151a610292c6a70f0d7c3689386a8cf1894a1e54658f3a1ed2a31c0750599518611b8354a8bf100c2135459a58e5162a2ec6551705516e371875ea8b321cc27954578dda1d7aa2ac6290e95514e34d85ef0a1551463488744a89f1bbc5d052338caa48caa26c09b084d0f1e3318701078e164aa25c71d0b2551263688748a88f1a5c2f5833ea88b08b41345443845a0a82a20c22d0c2d50fe248850ca87b0e6c2b5543b83ae0c0aa1cc2d726c6491aa1bc3470d8950d6243850ea8674abc30b54318ffa50be4058328a7171b7c9c5542d8e8a1fdc3af542ba6c60d4aa14c7010d89509e36f91faa84b17cc285542390ba219aa10c62b0e89507e26f84baa83b0b5c1a9541b83ae15d2a0cc89f269d200e4018318a82f1bbc9e454158aa61bcc462541385ae0d3aa08c23d06a1503e2ce8594a81b179c3a2482190421ecc083540b8f2a236a964d2c9035d502612a82faa80f1e3c3d3540580fe01ec2834501891e1402a01c61504d1500624a849119ad4ffe169833aa7fb08440f953fb82920cba9fcd32105694fde03a848aa7eb0b5c17f426184c2185a9f9c1d70c7615e29f8c63907594fbe1b38756a7db19a430b53eb8dda13743af91f50a914fa6118834ca7cf0b5c36253e58da213743a488dd0a914f8e1f2820b260b4c1423653e191da1e0c3a253df8c464f763678744a7b708c492353d9839e09929e4c49127914f5e36886ed09ba4f569e78548a7a70e2c1d451e9a3d2142c2f485ef0e8a1fdc3ad53c98da24e148f4850b11da4f229e8c22306814f3e44388850f0647849e6c7450bca1d6a9e5d1e10a16))) (q (ReplayFast.packedGroup 6 0x540603e9500acab156c2ab863f11a62d9430683f70865346608c8da696cb0fcc1d648d38b5a18fc1b586b30d7e155c2ac855d0ab609045b29653075a01e403e807f07a60fc41fa83e92caa234c1d7841b036e37446ef8de51b9a3764b2787070afa59646798d1909b2137468256558ab6155c5b283ad00fa01e42d69655036e3742b2ac63f06d61aac3ab85ad16ca1b0417f85570ab60ebc1d6852500f201f41fa811101e21b04307834d036e377c6f296551b5d2cb6360860f069a393c7138e591c1e3724139830b066a2cb2b2cc13b01de0442b2ac707293a31640a88becac67050cb194b658b5a0dacb2a8b652cb2377c6eb86c10d5600e41ef82fd05fe074c01e965b2cbf036cb2ec143036d596e2ac85570bb215746e88dd31bca34d409c820b0e0e2b140ba8daf01e20444033813b250e365404680451aba0304963880d064a0c3c0f88dccacb3181430794f70efe0adc1c095ff220f063c1524b65acaa16b431f86ab06d61b0434482c10d1a0b0c15d8b65036e050c17f4b658aba15640f7860d1ba2377c6eb8de51bb6441c6e681390072082c38380471a6a10cc066841d258e32c45b2880d03be0c92b2bc6c10d560bf2b2ac63f06d6594e3078268aca31aac36082feac93390c2a28e488b5b16b4a46c5590aae087ca4685dea93f527c1975647840a07fc6f3562f807200dc6f7560b87ca0f8472e530b83724c2ab01d60302f205bc6bb56039afe05ac6dc549d8aae1564b018a6a9a272084b174919828a53522d6c63f06d6183cb20960b0c1a15642ae824104d609a410b82f10d1a0aec0f785ad08660cbc53c8125029a58d448c8d911cc639ecb068d129233591cb2580d107ca151472f8e0b1a9a011c0ff841d24b516b62ae863f06d6183c13582170ab25904b058269057607bc34682f10c1a155c2ad82412c9a106ca4e83ad07a60fccb2796350b5a5924b25962d025e2b0448c854509d23524704891f2a0924662ac949b1c16353448c9504ac9f374c6f28d351af2376c6e68ddf006605f406680a5008e07fc0999326ac9b155c2ad83aeac87590c3c645adac6a5924b25962d006a04bc08687b50f3216b4560c0c901a235222d6c5570ab22b0455d8915156e16b49634ac1ac9a2b0448f85a5258d59362d085b712321e32b25cd1715655926b068a62ac8f58f46c48e5d1a92382409783e10192011c0ff96458f1e1e343cd94d98f325362b21c799021929e62ab85591ba6379469a8d791bb6375c0be841d14fa29de53c85a114ed59060a49633836e036c134560b8c7e0dac307963304ca086cb1f8145065d3366b058cd8ac7f1aac3608302ac7b00d401c8d84ac670bc40e2831d06d6155c2ac96332c6a2b145358a6514ce29a4365861b0dca55249cd563b83565842b1cc21b065d583673a85451cf5576e028860f0ab2156c1f583cd04d609a401e821701be576cb0680809abf011c0218d5eac6f48dc0f85635ac6a35fc0bd8d2eac6b05dc0bc8d3eac67374c6f28d79158a05f469a5631ac62389c0fd8e0eac6308240ff8dfaac5f58bc72755eb87da57aab17c17906c558b66c585451b1158ae738866f1c4958a62cf8c7c992733b42cf8cf29923325464985a1192131de2cf8c76ac031d5471b4ac5ac022b12b13ca5914ba0e6c53256258f4602a2b11d51d0fa1550e30d9542ac3f587c630562187e257bab0fc5a118bd345e2ab8559155e16845564d13894e2a4a688cd131a2216bc68b4d138b42169c689561d8ac2375ab00c5592c02169c533561b861e28fab0cc1290231585e05e96158706069ab09c049008a3692b08c0cf25dd583e54b85a11529583609f9608ac17155c2ac8cd50b42334ab04c6b30d7e15642ad84d92c0f111c1e556059cf21c1c71b560394ce168453256018aae156455f85a1157157fe2ac855d03e157f63b6877eabf73784afcce710a8a39e2afbc33f2beb17dc28855f388ca0e6c72e55f1892a1432af7c5570ab60eb2af6c8830f2557ae2ac855b09860f32af4c42d07e20eaaaf3c30f1b295796036806f036d2b162ab855915762b142cf8ac0abc7155c2ac8a99152e167c54a5539aa724b42af0c5570ab201ac03485dcabbf35440bb8d8cabbb37ac2b08e2eab772abc2cf8ab0a7231e3cadd42ada7220ab2aedc14d0102086c10b8266abb305840ae9286abaf0aec1c155d58aae1564ae9c07d00f61772ae8c077036d573e44092e306755736202850eab970fe434595c981be1222ae3c6db0ead571632386e324ed506e36f941aa5870fbc96147918f2213c2ae1c5fb0c060a82ae0c3d9070a129c1de84f3107e21ca961c213258556fe1c383acab7b16440f855bb8faa06caadcc13f2a6156de10881f0ab6b03bc09d8122ab5f56bc13b95b384f244a2ad7d5af04e656c60cd8f8aab5f066c7c054af892a52baad6c6b70d5e47ec1c393b8ab570b7411d834cab53166c9d6859296bf11942318b5eab4f1904135554b8d96552aa25c6f928961b12ad2c0df0865568e38a87210d89568606e8432ab3f18cc23f8434ab3b18cc23e83a3086554f627486e32a7a1522acdc0db26ad56663779276ab2f06741a955958c661a3aac9c4e925c15646466870cab1f1bb424a91e8ab1b4a7c479936cab174efc3ad51e58aa64792ac4c6c30a26147c8ee8354ab0f1d14ac2d25f262d560e43b9316a40f481c9b755818dce) (q (ReplayFast.packedGroup 6 0x241c01080e31042244407880ef021e0ebc293850904d6074c17882692c6e328404083d32cd6344c41180390f2e34f469c961b1a611e5e06487971b2636cc6db804502524caa689d66b1b7234fc3cbc0c90f2d3286360860f06a606a415c80d72c2924461b5813b0d561b04488872d05fd2446410890701c6028c31f86ab06d604ec3ba87570d82155c2ac82410e86244407b960305fe1cac68995bb19421204aedc5370a4d244641089070c7e1aac1b587570d7e1b0408088d38a2e149a410c9070042028c31f86ab06d604ec3b787750c1e59d43ab86b30c1a1afc3a185251222234c07b96510e5a58fc10b832d104210b4aed826909b2569404084730a8520863a1836b0276028c48389112ca2038c39682412c6a2082af1c4b71b5920865318ab32c5a2084b2448d381c6008435f860f0d8204044698268aa2f131c27f48d3ac06106c307967504825944395872d027e086c55995e3085a037c04088d307a6344ca8b8d7b1a5e011c0ff80c924b5545e55981070f6a1e74af980c92a2d57ce6a28c991a99578eb28872d0e56580c2ab855904825a0c650cab32cfa58b408387b50f3a599c53ccd490a8a3532488c63f0d560dac3ab8525120e0084051813b0ede1dd430796750c1a1b042ab855b01e2244453c872d16ca051c17e81d319420fdc13495a501013286306843294f3183c35986ab0e620bc41354911acb21acc35f86c10aae1564355872b0e520bf40e985dd07de0fe426c891114f23284af1816f1886370c25b8d92abc739246cf84b718853286b3e816f2c912446360860f06a6153c2ab85592cc229745328a6914c629bc5338a5314c21b4cb3e87350c8e1bac3ad83371941241e31f86ab06d604ec3ba86b32d02241c08895d52bc5241e31f836b0d561d5c09d87750146241c292968103a6183cb3a86050d82155c2ac855d0ab61d0c17f81f10e561cb448883ad00d601e41349287059a59a4943860d0c1e58ca488d5f32c06183cb4096750d6618342ab85590d561cc410b82690866576c4889683ab76344e6e48d131b2124462ae855903e218343079633250e01ac026891b12225824a4d84dd122557ce30782692d02183cb3a86050c1a15642ae82152b4a0b340f895f32cd24a1aaf9c01f2be6550ab40c60f04d557ce1bd8168920f155c2ad83af014618fc355836b02761dd43ab87432d021aac35995f3120e1b04355963f02220cb417e55f38d821aac39595d52cb5241e48395e382220bc448ec1470e61241e2ab85592d06145cb0195e32b76074c30796750c1a155c1349633250e01ac48e8917120e542caf95685811a4a1ab41cd911a26145c6e44d139c9e05e4097824101ce344ab40c63f0d560dacb3fc5270ead56eeadd8aacacfb370c2a28dc0acf3393c0b78dc8acd30234b27c19d0549590621e8c20ab071244ac15633812e035c05a82ccaa87012c03282a5059950be5f293a386e62e6a650c491274532762a28e34814718fc355836b0c1e1b0405196412c660bfa051c63f06d6183c051826a993719bc6ed40a386d6374c09d87750aae15642ad82411a6a59e405182f10e561cb46bc8de51bbe48740be83e71b9a32646eb83ad07e20fa46ed964f1bb215f45578465157d326625395e2814718fc307836b04d20a9c69a8dd30d5604ec3b787750d66183435f86c10aae156412082ff1ba2028c6ef87310b3a4c8c1f783f507f237646eb8ddb08661074b3d8113096e136464d8ca119323274322954325a1028e3ba87050aae156c3948b65028e37946eb8111041603c46d78175010e50bc3cd96770146376c20d9668acf31b04355967905fe3744095967bacb23652b3cc2f10e5a35e40998dde99d3169c6745677883a03340525673824e039408b567186160c8a411cdbd1a8a03240438363013a1e74411566f8b4e31aab34c3f72a15591e455887c9963167c658560bac16398c1ee8e74a66f591c99b8df8acc700440e34d658d121762559c137025e362a469c60f0ab21574b1b45ada58e1ed4084413bacd20dac307863f027609ac10a8268827716b409d806700421aac1b586c12cb504ee355836b0b5a1b0409d80752ce104ee31f836b2ce6183cb3a813b01010c96a7d878a8277049431f836b0b5a594c2ad85570d5659cc1d6966311a6183cb3a86c10ab2157412082ff01e204ec0a3928701060234559949d2c96393c71f8d3f1c9235946cf83e7041600e4064870700861e2c96387a3101a02a4192826f061e07bc6ff564b82f635546a28d4d1a5a0f9c105966ea93b38a40bd8d3c9567592ca4e8e4f1c922b14383868d2c922acab3ac03d04d559ce2d686ab06d61b0403e96692ce3535417f549d8e860d8c411879d293a3554064809cac9738e471a8ac52c961a342a28e32904320841b1566f80721c1c02180c324a559b69638707101a0ca2b34c36b11a659a4b35d66b1b7205b469f566b82f605bc699566986d6598c46982410e8652746e48e4f06c6208c6aa879d2ccf0324b32c0870139598e31f836b0c1e155c2ac85d90d1209a2b30d64914c529e6720816f1b7d234e355836b11a629e4b2a86c10b5a0bfab2ac1470a0d29e62ad855706d6234c5b285ad2caa29e2b2dc11105fd29e61fb83ed07f60f4c03e82412a0237446e98dd71bca376c6ec820b009229e469a80cd083a59640888d9501e204ac6d7817524b5) (ReplayFast.packedGroup 6 0x3fbc0938045006a02cc17c915f07f6335c8a796232b820b2c3829254ab83008400c95c0ac470fec02280b301c6008400c84b502361f0496395c1817e02040a592c3a19e488e0648f0899af0fec02280b301c6053439796ab262602fc25a93809067046c392c7c507790bce16d83fb004a008400c802b0e5e588c17985df093650a22dcc02d29a50be601682f90b0f534c8ac42f9a9c61ef43cc81272a4d0b8e093804501660fe48ae951b1e1102ce059914f0416458c101911503fa44a40fb802b1c2a3864171839d05f10b8e059858705b60bfc35686dd02025b8c8b041dd8ae2177a059c587208607dc01680b322b60b6c0ee85b91fde1c9418194d322b20b8c8af814d0f731cbc19742e3870a018402e82e32a4e129c2af87b510660e82392c5b91fde077416d80b322b6161c82181f7005a0bcc36f96db22b20b8c8af814d244516e60ee82db03ee00ac70a8e1901ea0bd4b5886c509ef44a41cec58b03e10b8e25b806100ba549c25387af0f6a1ee441c883310ea13c4279870507390776059915b0b0e410c0fb802b005a458c0ee820503fe445489482f103e23fbc2bd86f90e020b8c0ec96e122be1c9431a864109ee16e2392c02b22c6081488a81f703fe44a40f682e3288a07622dcc3af22b10b8e01580b303ba07dc8b181ff225207c438086f90af6161c102911505e23fbc353915b20860b8c8ac91fb0c5e13dcb6f915e89ef017425b95c1094e16e466b42e3a2c600ac05981dd03ee07fc89481f10df20cbc01580b303ee458c0ff912903e215ec2c38205222a0bc47f7915b2086018402e805901c600b403e814d02920ea48af90cf083612dc7848177020e1ebc3da88390f3a5acc1de41dd83ee458c0ff912903e249642c940b383ba1b640ee81f700560b8c8b181ff225207c437c8e151c3249247f781dd03ee00ac171916303fe44a40f886f903da081488a92c30e0a385470c96a5093a03fc84680b30e5a457a059c26f0b0e410c030805d00b202cc1f483eb22b2457425395270f5e1ee43d1887509ee1514867818f0f2e3e2a059c05d00b207dc071802d2d560f2421d80b31f16529c3d387b32dae041a171c1dd0e0a161c821806100ba07dc015802d1c2a386438c83ef0e4a1cbcade924922be44a47f781f9222a534c8ac84a705c6549c3d787b90f4621d4b7384f2ab7b16340f852c3865a07760fb92c32b7a3fbc9fd81dd219d5b9e02c802d1c2a386425a96d90792162421d95f30d8a3e2c07f94a7211956f60fb802b1c2a386492496b12b7a44a20eed6e122be07749618e151c320b6c26741dd8b0e410c02e8059005a5b940d987d10fa61eec3cc81dd07d2549c8ac56e58a8a45741f584470791077601683c90876161c821805d00b207dc071802b2be6111c7c5915d0a8a045c0d987d10f4602bc13781dd03da44a2b71c5170a514b0e35686a71c2a3864b5286df222a07e410291292586458ab70c1f72dbf0534197439d80c207dc1c283b9077a0e742bd845d0bbe0fe48ae56dd82e25b12b6dc3f507595b661f783cca627053498956d782e23c22b11c14d0e5e4c4e1fd85028fb7588c0d745878b0e1f6c8a7520b804200641f893128b0f082c8b181f7005607f489481f1040644540f6831d01de03e4905858703460684a2156d58e4e54ba926c107249a06ba3edc13f0fb603ec0fb8e151c325b5c89481f92daa4452b6bc13f2dae458c3ed80ef01f207dc70a8e190b165b4c91156b9ad723e2ab6bc7db01f607dc70a8e19040a082c88a914f027e5b56b5286f9065d1f6e0fb802b0fb6458c0ff96d08fb703bc7f7806100ba07dc0718e151c325b54a9786df0db21f6c2ef56d581de03e40fb86a705fe04fc38c832e8fb70fbc1fc83fb07ea456c8ae915f22b2129c08587b510661f6c20e8f08ada703ecb5256d183e244a2b67c4a72d9b0ea48ac56cb870e0fa41d456c987e613fab63c0cd083a027ab62c087013d5b0e1eb83b890e304a44388118ad83087c04056bf822e0c9cb5ec80f0f855aee04280c101555ae614b9156ad6f1f4c0da56b587ee1412b59c00f013d5ac60fe81f9229e0bc488a56af81e2580aa78c04929e15ab636c82d724895aae00c802101015aa600b801f010153cea798110ad4f492408856a585e60b8c36254d9a6325362b51c0752d4301e4283569f808a4b22b4ec38907552276461889d0b05530e1fb844729855a6e37d86f907995a662ed822d28c55a5e10f85de85cb0b9417a86c4ad2b0e1c93683c92d27198c2ca5513825e544aa8bc3f70282545aa69c3f529a55a4613c80a8ad1f10f4055568d84ea02a22d6c0350b595a2e01a813307c616b2b44c085083a028241dc3f7091520be1ea838507720e74417883aa9d31b9c24786cd0e1a233443284bc85230daca744285850a0a4430b5687896e0462b41c0e7020d59c612480a0acd307f4b3856618f26203c19156338fde0792b0dc7550ef55856101830d0645580e0a38110abe711541e4521580f24852addc1f90372072a9c8c21f042e15d2002c83f258e00141dc532b819e4e4290bc48909063a6e31984369a27023c14280bc994306c4926810892230fa422a93b6920f037c90b48d980720f7c963482387e2208621683a88f2f0224054413b91b23a6c0b78ea6814718fc12087430d56156c2ae85590aae183c1b587572cea04ec382876f0146)))) (q (q (ReplayFast.packedGroup 6 0x3fbc17c872290631c7c389952e904300948b18fef006a017c0598587219e0344a7887a700561c8c0b5908d033606747c59157087a02bc13781ed2b5d1c8e02480b3004a458c1ed805f1fde00d42c392c9219d161e02f802522c63fbc01a80b3093a45742b7858722b516360c2908c8b0f06140c7908d1f16031c044843d29e21e9c055456f87da052c26184fe890b05c404380cd264e5b1a02fc02522c63fbc092805f025e049c0998131219e410c8af914f01ee03ec8468f0902e2021c2b791590b0e456c1c2848522ba12761fb849c8b0f385470c83ed099615b4b6a85048adf00b470a8e1907e615b4a9786df075915b638d84cd0a09121670a8e19083a5b1c3cd8831073e158488a96a50e36133416542e3820e54743d7426d827a05249af41058e560bea012c0250e3a3fbc08285871e1209b4012848522be04cc2c680e302121ed4059802d0ade0b8c2d6968b11b20f648ae915922b615b41e485e308ea0eaa2c6c0b301c60f4c1fc95c10b5915be25a8f0904da04140718fef004a12148af813302121ebc3dd856f2d56048408c90428adf038c09981090f6a161c059802d017e5a2c46c915d22b215b42f1847f075512162c380b301c6008400c802d07f61c8c3e39159090a410c09381090f5e1eec2b780810a0a02fc2d683d50986456a2b7c1270166052c91e90cf22b60f54a8a448587f6161c05980e3004200640a08081017e12142d683d522b613de2658504890b03dc846808700320fec01081410102017c0978131219e453c24e856f01aa4c4c8ae8f8b096a132c8ad83852a5500967f78e151c32009409381330262410c8af914f2a6a4954a9740259e120094171c0c90182433c0c78f8a804b3c24136810501c63fbc2c38025222a02cc01685ad07a60b8c20d848507be5b32242cfef004a44540828f0904da0b8c20d858701c602cc2d683d3005a457cb66802d07aa0f742c6915a872f106c1e9855f072e0eac8ac42e38b0e038c05985ad07a604243db880f0f6a1e740108019005a385470c809f010e02148468f8b01ee03fc07e90430d8a0b8c8af84c922b60f5c8ae80d9010205348a796150332455a171c0e3016616b41e98109005a5a2c242915d22b611242c483ca84db161c0828fef006a02cc071802d04da457c09984a722b245841fa83a9085a457406683e326d509b60828fef22c20fec70a8e1904da410c0a0922484db02cc071812704da1c14397914f020e1edc407832884db049c1fd803501c609b486780c9020e01141fd80b3005a1ebc3da87bb258e141c91e915b07aa0f5c8ac882122b909b60a58506820b009488a8fef1c2a386413681052b7a3c240b8908d22c203dc07f80fd20860b8c27b915f0296588a27bc2e3008a00d4059802b005a385470c84a72d9e456421683ad22ba157c2b680cd07c61b143c687dd2b7613da136cfef04da56f686782f982ee3c22136cfef05f2047c8218e151c325b5c84680ff01fa09b4b5595bd22be588e38b8506ab7b03748ae80bf024e011401a80b301c60f8c2dcd2c70f6a042a136c02502920bea131c2630c0609b217cc2e3023e410a171c3fb22be04cc1f7915b07a6038c17c82e2823f03dcb6b908c804b3fbc012904301ee423408f90cf2b7a5b5c2dc55bd827a00b470a8e1929a64564253915f2a6a4b0e1fd85068b733fbc01290432586161c08f90cf027a16e405980e3004200642d680bf01020fe4a93d15d019a3c22961ce151c3204cc098915f229e54d4b699255899a4c4a2c3c02b2a4d047e0168587004a410c0108019258649548ae83f9023e0202a93c049008e456cade9128a4ab009482180f7211a3fbc650915f02820fec92a4ca181a205ac09780e3094e151465052c39fde009482180f7211a05ac09785b90166038c016807900ea02fc92a915f094e16b4024804322b63e2c26a95f2a4ab00948218e151c324896a9a8cd7898e140a2dcc02520860f4c66b915b0b7245641ef915f02820bce26584fe804b00b4179915b0b72456401283df07ba457c2c6d4c322b912760a580dd2d550096179915b07de3fbc0938045006a02cc016849d0992489405f878b0f7616340128021003200ac70a8e190e5e4c4c24d96a4a44b0fbc0938045006a02cc00c9225029a453c91e87c30f82203c96387b9064548f60a6858d87de044c071802d098616341e6449d893a457a2b7c0dd1e1210748ae449d893a15bc7f782f322b616e48ac8127008a00d4059801905b6549c17f87b5258e02fc912814925851276179915b0b7245641f78fef024e011408980350166038c16d95270f5e1ed43dd92c7093a48f42c6c58d26be045a24ec019017e48941f7802d1c2a38640a4832d219e177c06880c30b1245747c596a5089212741e442f39fde00b4179915f24aa161aae0c0cd22b949560939527090b038c3d782f98f765a1a179ccd705f23fbc0938045006a02cc70a8e1907f616e48ac83850f721e2c242883905b60bcc91e82ff0af61b641de84b505951ee60898021003200ac05f8081029a052c8a7935f219e0c340f680c32d7112162af8385024e01140898035016600ac3c58063107220ac1cf841b090a49540f887b926bd49561fd857b0b8a0ef425a8502890b0fec0898075029a453c9af830d03e207b48ab857b0b860a5c1dd8f8b087610f4242915c99af0f542dc915885f3) (q (ReplayFast.packedGroup 6 0x3241f092c681e704a417c87c1006a0114012807b00fe02cc0168e151c3210ec2268f8b01862084963915907be0f848af962322c5017e911805f22ba038cb0c812101e63e2c3de9319004a01dc03f844d0906106cb628f0880bf011409480e32c321f0409087bd2632009403f80b3005a034424e91591e12017c1d4449d80720f7496340f381e604860b68f0881e7030ca5c843b01c658643e087a90f7a4c640948045004a01dc03f80b3005a21c4079915b0792130c8af854511b245748ac9161085a120a079c08900ee01fc42a915d0906106c04f8f08804b02cc071802d004a03bc82180450242433c09480f322ba384c7c580c3093a457c00c8f0900661ee48ad88232c321f0496383d512224562411c4b524291ee6079915d093a1ee48af449d9c2e04848678e131f16030c079915d004a03bc821812901e2423402280b301c600b4650915b22c2208c8ac803907be23643c587c10f461272905c43b0791328609090cf1c263e2c061802501de410c09480450166038cb4387c111b232848ac4e178242433c7098f8b018603cc8ae802501de410c09480450166038c1f583f707e2456c8af91592d0e23643e04e1381e6457406c8f09004a03cc8ae801922be32848ac80ef20860484867812901e2423402280b301c600b4064816d1c2606c446c87c102325a1c25a96e522b500660108019028e0fdc0404e139942456401c802501de410c09090cf0252011405987d50fae1e3c46c83d322be051cb554ca181e64574016891190464582079c121219e0094077904301e2423407a80f3016600b4171856f1e1122761f6808090ab0224b4742e387a60f941eb916305c6456a2b7c16d00660344264c1292d3d0b8e70a8e1907ba0f8c8ac84c922bd048601280f501e600b470a8e19028604848ae82e32d563c242b783e507ba0f8c1eb916322b2457c8ad84c98f8e1324362456f81e24234077904301aa3e2c0438033017e011407a80f30166385470c856f22b65a3c3d3878f025604b48a7915f05ea595436286fb242915be078908d01de410c01980450166038c016856f22be04b43c587a30f761276a538119087612d41e442e380f25974012426d8e361c9c9244121804a050c077904301c6008400c802b093a0374905915f0102456409683d307f20fac8b1915b096e0e14b4387c1107e2272012c26d024204f4171915f1fde24442539159004a0124021915b1f160fa406a96aa80bf106cb6240259fde038c13680f7211a0b8c8af96d700be00948b183e70166215401a936a9223048442a826d004a458c171915f07ce017c7f780350166038c0c38f8b008616e2090c85504da03dc846802522c60b8c8af805f1fde433c090915d122232848ac491181ee42340b583e70166038c70985ad0092010c8ad8f8b09aa2442709c54501ee42340b580350166384c1f4915b29e24c92709c54501ee42340b583e7006a02cc01696cf08363c24043809f0f361e84a78885922b611ac21d94ce82433fbc13680f7211a433c0b58855004a458c171915f07ce017c01a80b301c600b478480871c260fc4090878d0b5a4c6491e96ce8243008400c802d0092010c8ad8f8b089203641e481210101384e42a826d004a458c171915f07ce017c7f780b301c600b48ac84a70b5a01248ad83eb29a12276a6183bc90ab09b42c6c1a11f16030c0c590ce8953129c8ac91612d9610b4a9344a589aa0c42136c02522c60b8c8af83e700be3fbc05980e3005a410c022858d04da456425385ad095212d425b915b062348941f5952684db1634821802522c60b8c8af83e700be3fbc188826d094a433a254c10929f61eba252c3e7008a00d405980e31e1203249b54311808a00d405980e3005a12d425b915b07d20f24912843b088e1e3c2d6915d10aa1374b67841b08d509b6784826d22b60fa42c69043008a00948b182e322be0f9c02f8fef006a02cc071802d0622453c0a496ab017e03543c685ad1f164c649894311a2b60fa41f380350166038c0168e171c261c1c14b84a9094a5b3c1d6855f062245743d8c42d22c10c4602280cd2a361e4c3dd8883023616f42e08309061e0c44322889c852f04243d884f284db16348218045004a458c171915f07ce017c7f780b301c600b413694e30f7a1eec3cc810922c23c24a8d915d07e210b4b67426d9e1200ac012916320860b8c8af805f1fde09b40f69515019a03048ae8f8b24160a5c0a49157061a453aa8ac04507ce00d4059832484db16348218045004a458c171915f07ce017c7f780350166038c136920b22ba03349b554c38af615f4b685313ad9e021491ec41b013d16367f782f9219e3fbcb6b858ca44b0f2422395f322ba031c7c54587833a455a171c05f004a458c7f780350166038c015802d0b0e433c171915b07da48948ae80d107ca48f408f9043008a1e2c3d187bb0232045c25a83c9079a10ec331931303da09bc05780bb1f154c4e9af8595029a1c6c282523d804a458c912915d07ca161c86780d105c6456c1f6805f1fde00d4059802d09860f2421d923d208603dc846845524ab3e2c0219407294d48f606880350166038c022936aa44b0b8c3dc915a90430ea420d94c91e111ee601694c28e4719b424042e390424574171951720850b8e7f78587219e20848ae82f907ee017c07187230f720b8a391c587219e) (ReplayFast.packedGroup 6 0xbf2ad8c02f071e5432ad7c1cf038556762d0934eab3308b431a8616aaf708bc13553bfa77e49da401c6f303be200c2cf934e99d316bc67454738ab251caa15c74128551d8e2a98762a47b187491e52258c3a489214bc133052d557609596beaa8701a4aa1544b8ab2512aaa5c5fd2ca5548e0989522a96b04dca5a53638e824d8a9b3c05126cd4c96377932499430f9c65055358e825ab2a95c1292c29549e044968ca9d3137ca744013818e004aa8ec6532ab95456289957aa90b18e4a4254c18bda530297cc6d325f14c4e1699312aa1b198497e54fb8c8e566270bc12d1c2d538e098810ca9bf04c4b414855818e2152a6ec0cb2ce1536e063968ea9a30fa4b4a54cf825a5a1aa65c0c72d11532606094c883c707fc0f154c387ea532a9cdc6e52735077610c81dc872f0d9c1cb54b982965ad2085c40d0215521e0fc9486a96f1024ace54a98c36552aa52c16d2ccd479632791e4815b03040565427818e52a29f9c0d32949235e09388d6917b1ce445e48a78716229a9f8c0c5056658943fc53e782865352689c0d71a254f861f495bea76f0fccaf7536b8dbe4fca92bc3e9276d06ee0dd9256860b0fa4182523f807a48fa9afc66901760a92992c373103a4992989c22706e60ce297ec6fd2b5149562e285c30efd48f69f095988e4f0b6c3935225a77e5662911c1771ff1482e0eb95a6a2c70aeca2245cf8b9e0e9a8acc1510a1d453eb658592a253143c88ac48724ed410e2f285eb297d3b4e10d92fc85eb051417a96a681e70ea407983ac9c330fac22383ce83bb0fd40ee4e17896e03b408d4005809212dca5b800500061f0408d4e13808a04b43c744f3a84e07620e4c1ff0ac206e40e442998dae15d2052c0d7017a344c048406180c20164052950d073d015611c82990121014e001805300aa13cc437811899af19a422c4ca1841604e43c749118c6a1a3a483c0dd036d21ce98c812090e3051c00c8110904717ec3058264904303749ab47e1a48a0b2a3e3c0d901791ee610e89068f63025404986168f3b4a8c0f8472785b200c238bc02f03b116360dd94da8b0f113406c84828adb197420386330c2d15ae3a093e689ef0b6416d92ae899b100420f44a9a4fe19d2252c3eb07950a8e3d187bb0156002c08b429b8546182c14d449d8c9609f2229c6372b8d0e5e92386dd0623180c3ab42f391da47bc9ff42e3a7e210d2136c8e3112e15aa08fc1430222535407a8522821708cc04b410984523b4a07dc1850a4503e632c868e8167049ca6e405fa58e21cc27a40259c2a3864012807f00f6017c82180fb096a02cc8af88310a0902ce07d84b504da017c82180ef1fde00d407b908d004a01fc059802d01f2042424e96cf09ba457420d8f09019a5b743cd87a10f1e2164024846b2416456a07cc3d901f2456a084c26d00be410c0778fef0166038c084915b0092047c2c685ac821303ec25a826d00be410c0778fef006a03dc846802500fe02cc01683c90876042492a802d004a01fc07d84b52be50426016805f094a410a07dc26d00be410c0778fef006a009405980e3005a0c448ad80f901f6458c1099129008e042408582e30f69042601280fb22c6084c89480470622456c229915f01f209b402f904301de3fbc01a80f7211a01fc059802d09525b3c3c68f0908364c64b6e40fb823e03ec8af831122b609b402f904301de3fbc07b908d004a01fc016810909525b3c20d8f092dba1e6c3d996828213047c07d915f0622456c07c826d00be410c0778fef006a009405980e3005a042414b87b50e0e453c1089129008e0b8e25292c6823f017c82180ef023e3fba07dc31122b6017c821802500f601fc0168e151c32132c282969b0db254ba07cc05f2086009403d807f01f2458c1f382f322bd03e6016805f208603ec07c82e322ba016c13680ef1fde03dc846802501c6084c10c9129222a114c8af849d02161ed43ce87e12b760e5cb6e8f0888a7017c82180f901f6009403d807f1c2a386438b84f68623017c82180f901f6009403d807f005a385470c831107b20f541ed915f22b2458c38b87c70a0a1334a97431180be410c0778fef01ee4234b6b805f208603bc7f780350166012413680f7211a5a0c3da858d258d09b602f904301de3fbc012807b00fe385470c81330262457c8a7856d2a5e1c9c66b405f804a01ec03f8e151c32017c25a8311024e04ac0968fef229e457c13685048623017c25a802500fe01ec18884ff22bd0c9607f94de8623017c25a802500fe00b425b915b0792114c1e68325211a03f407883110422085c10f85950d4e0c0a090c08502410c468a7805f096e456c016802500fe12d41e4844722ba0f8c059804506220c9484680f11fde00d496387c101c6045c1868586864b017c25b915b005a009403f84b50792111c8ae83e32be63e2c21d8311008a044c05980e3294e1e9c3df878f022e00dc88a8217041a4d7a02fc05f064a433a24ec02500fe00b425396cf0f624562192c02505f301ecae841218182027a079c6390ae9017e02280b3005a04a402f908d01fe03f40788fef006a03cc8ae80d105c60c92079c05f211a03c47f780fd01fe04a4022802500fe038c01682f92c321ef43e093190f320424079812122b20ea420d8f090192027c04295b0824300d4012807b00fe02cc253915f29f2141c2eb8f0922c6))) (q (ReplayFast.packedGroup 6 0x5d3c9238c612b56182c97e57d38ee2318c8de87552eb60d345a8823115e60b1c1549168afa31ce411396f188025bc296ec70525ba5f446288be5173631a41b982d30e721ba436692e711de14cc1658c43091e137c72a88c4afa32f9496e97ccaf9f194c93b88ed25324d2abe6c491173631a437486cd05a61ce4be5d2e711de23142f69424af9347c41a052dd97ca4b7429c8c50af8f084c0f952dd89222e6c16987390eca14fc2a087691886308496e840510f614440a88a62af5f5ebcbe2c7050ef55f0e39988c3118a23b447094acaf5f14fc6218b9b18ce14e4628938510ce1ba426f92c5119e1c1416596bf061a5eba9d4d3a911955f0637192c0af7f232c2439284af7b1b741b39438af77191c94257b98f6205a2a12c7370eb623bca1288ecae971b74ba582feae8f123cba35735912a217c36684b32e6a1c22b84c79510b62334b8457818c7a5e02a5fc3750caa08a4a5f57b78caa1d6a987c6cd091e137c3ca930eaf6b121c28657b3918a21ec28557b18c2a0a8296ec48f0d9a5e7c96e8c60ae571014b9552b5a56a23babd7c52923795eb63058268af5718bc8fd57a98c6a099aa56d4ad0e895e9e1d28392af4b194c3ad57a3af3e21eabd0c35d0e915e7e37384df091e21a444a84b9278a498abcec6cd091e137c3738e4711895e6e30d88b0af33506c0eb868904c55e5eab083b107e21a3abcac62528795e4e36d8574af2329d41cd8aacaf1f0b9c362578dacb21362bc5c03d00760c0aa1ec31d07361b3441b885f287a4b6c0e2870705f6040c25957898cb2453abc3c70128554b2e9658756a5234a4492e514f8b86453c8fd51638c62458abc2c22d0c6a0aec134578382c65852bc0c5250ead5dfe32f971ea84b231494c9424aefb197423a868e8d4b1cd4352571fa59e5c7c29155c591b64784ae25547aa8e236abbdcab527be2ab2bbcc7830e9148ae39f865f2455530640b97788d4b530435288c525c65de6477956aae0f4aa4b8388eca98317d4a6052bf8cbe4afabbbc08501820282accc65f2b315dd61f98506aee7083c16241678e7a199c95f416582ce059494354ed80f253b2bb8c73d0cce48aa9b9d37326955dbe1a48616aedb170c347571f893e1284b8f8616adfb18cc23a96fcaed711d4bb4c40708655d9e3b681a6aecb4dfc08c5763a91e06daba7c3672e9d5d863d8970e9d9705f4765575fa91e541ab50d35702965a82baed37b287d481e231920726955d6e1be938caeb319842c954418c7e028ca20575787e60ec2baac8ab11155d4e22e887724b95d4601f803d0af15d3e1be95c0aab71674aad52f989224be2ba6c06500615d2e18e96beae07123cb815749881610d2ba3c4df2e13498ca2fd7350955437e46d92bd21be1244470885f11c6212cb84945eae8b5b2c8fd5743819a5912ba0c7270d8957460f595d0ae7f18e4219573d8ac20e7aaa0c6ad2a815cee1f2878eae7305c4778573787361332b9ac59d072a47eab99c2d72c295cc637c8592ae5f1abc35b8730ae5b18e414c474d8c52195c3a6572b8cae22c2b94c16b095d5c9e30a82668fdb07843f687c0ae4b0b5ca3048bf83be22fab91c035007212c2b90c6df28554b762a992dcae3f08e411a8030ae3b117c266571b882e10543938031039e0bf2b8cc71505c95c5e08184ae8b9f1b7c2e748b38956218c45952638d9a498ab5fc6cd2d7d5c1e3669706ae2b19a42088616ae270eb421855f7a57a4834afb52638dce498ab88c8cf072a2174255570f864a05a2b86c61b0b5e19c2aa6c6490b5e186c1cd845f29525534338570b83ae09aab84c17109614b7637888c48b0319cc96e8580a81f1fd4455827b0ce6076ca0757078aa61b94b3855af85b256bab82c6610dfa1652b81c4df095d5c061f983a8ab5f08bcad756ff807a098a1fad51107ea15d2a0fc6e7283d0fd61fa83a8995b187c30d8cacadfb101c21a543b8dbe50ea914c63324515bee3809330adf3026c3168252adef01ec03a82c4adeb3fc484781711e155bce8038f2902ee43bab78c62d11615bbe10d82c4addb05f487756eb84620b5c1b28352a7b70d949ed48798c9221e28f9c6df23e55b967fb909502e23c4aa30c37d28c1437e24896e4a13b427478e816d21bd5ba685090e302da3c82b73c17902f63ad2b72c4030a215b860bc817b1d490c461888352adaf192c33956d58b8a5b4e37c8594a3e718e48fd91f30ae9423684690ceaab7556c8fd56d186f65702839d07302ea3b8a846cf0902da4232b67c06310b211aab66c5750aee0fa41c3863907515afe37384df0e195ae686b8ff702d64252b5acffd214205c479056b380a20f1401852dd83b64b72b58d23f053a0a94b56c2152c495a7e10e82cead2b01e496b568f89221442b46c0df059d0e461c884a2a5474a8c0f7488f8dca19142d38581111e1c2ab45c62104a55a262188435007e4a4ab43c02d01e559c639b84911185599e2ba91eb0af1596e1978300aca701ec10881110601589606b82cea3e707448f95623857649cab0ac23706f60d529d3d285092a4e9c47655f385ae57cc07891ff29760bfaaf9c2d72aa2076403d82172cb54cfe32c868f267e4cc2aa9c6a72aa54f6611793d8aba3199414e951f0b29571e2ce8672ab8308dc9234b139536325404d8b1297731b8c3778bb8ab7f188c3678566a4f7102c93d55bda93e) (q (ReplayFast.packedGroup 6 0x40c0e8839505fe12ac35b82db0d3e308a385c70b14c1308e31b85570e761ce4292938d1846089cae88a5914be5bc42978a5a98470dcc1698a23125e2ba457b91ed0c9a2baca5f943302e64f424ddc33b11da47bc40aca5d2ba22bb2385c37305a6574440a8af0867726943ac870506761b2c3668c352f321dfa249c70503ae506c9b5970b23d655ec2ce96cb0c1608b438595a9063a554a19dc33b05a61ba41b988ef10025ffc44a88f1114226943ac87050e720c4c3bf97fb25e613a42ce870d06420c7c61189bb136629842a885a10b6a231462a8493091e31041e396fb183e076c8944c238dd20cec477889506264bcc2ce941b09d21c34aa786dd11e61e144d282d30e725e0461185512f2a23142479428984730448f6853718455f96532979514b144a618d97f1035a5d9219dc2d30dd20dcc47691ef06765f948948c308677553c52e86dd134a0dcc3ac870505a630ccbc08c090efe5e6461a8625067614dc60d49bb98a6506c2ce92550d1231544dd934f169d604e3119536b02308bc0f6580f870e0eaa18ad1ef25320c52883c191220d603605880e0b017197422c58098d3e4ca2c03c4630ce96016232861f0ce9600e3238670960b187c58256f18ca65bc219dc8f11096481422e88f30f0a23b48f797e70a9605ec19d4cb388c632caa1ec62528795db632c976cb00319642e191fb085a1a3aabac68f085e1674aba54ad919e23343c191e1295950f644a943ca8671974a1957ff808e011418d48a58fba2292bfec609086d5fee37486cd2f9550f6274943d0e19556e232955b0ce15fe639c82270c4222c240ac151102a44a2be5c2d30e721244be557f7a1f205ec79955778d9655dabfac4650a9a05ec2124c8b88c6119464557f3819e4b22bebc73b2fad5fc6329953ca2530d042f885f72251507e32c941eafd75fac53657e788ba5f9abf7c66928855fb62728546afcf5f9c90257eb82a2316abf1d2e311ea206c94f849524ee5f862f78510934b5f844d283572fc630f2bf4c615053d5f8e37486c924c952fe16994bf15a20dcc992927711da088c8f7971527fe054457857e1afc22694bf157e782da152abf2ca5d02a230c2bf1c36b15d95f861ab97dda6264b8c47a92e6934b2694aa7c7592f8926961ab836b134a553c36683730dd20b4c18984e90d4a5304248848f112a2bc46208709044e167499283c70c9a3152aa7c537134950a62998c0a934b0dac366835706e61ba416986a5091a124424789a5183e5f7457849a586d61b7439d83570eaa5f8457589a1134a307411393252a9e19343068417082a50a461257e18ca64c94113853315dd5f7e2f89276afbb089c3299324afb7118c2a35747844e5d1a9dfc65324ed4996169837320861d1c93293beaf3b3c5c86d816d21315d1e3239324ae131c04332859484bb095412e86168b2f19642cb48b38aa20e6c45954298e4e50a2084c65502114f1e1898b9aa2c71b34ba34ddd84620b12189d16306260d9cbed43139bba0c4c1bf91629bbb5e746ee8c510922458c37483130e0a31a41bd8b512e1223b494c934b18424f1c29397b78dba4b2a9e3c7050efe19743748c690626458c1bd8b512e1223bc434840708ea1ba418981a50a7a310c22c84df278d5e768b183130e0a0dfc3bd4ddd86261db438291632fb6298c37483130d9a31a439a97b706f62d44b8481910a6623bc47682cb1886217c24784df2f3a5c0c46181791bb95ede63487350d420b4436e9781181e0dec0b18b5106a65bac29b97b70caa088c5798c212de223c2bedc3130e0a5f363b6877aa2c7458c3b68312a2c72f9418983832f8a458c63486e906260dbc36697cd18a20dac53197db15e5458ebe28c690e0a1dfcbe6916318a15f6e16997daa2c70c4c16986e906de1b34531916315e65f6e1ac86a5091e14cc62157d986ba298a9dfd043277d551e2489546a4cb236c2f8920d24c95f5e3349440a70f23849c357d583ae098aab2c6652ac95f0e1698340ae430b5cb90481390260ce2aa3d7c30bce17b4aa38744afa7182414f57c98dbe5c1abdac6592f3d166eb59859aae071b34b8157af8c3a1d12bc4c5f3257a5a3aba5c2d7060603c4aa8540b8aa2502c9ef4cc58c8e194c6625745809a012c0d3541f8c5e170ca0f570986ee51c2b83c4df0d9a5c22afad1fb2d964ee2a14c499285147ae9b5941b03ae47ac10e8262aba30d64989554f86e60b4c291814f2f921d7aa74c2272649507eba28596a78b100433893c508814e3631886db2f114c3e3fb936ca5fb08d4ae852dd903a0d0272ac29b04264e5a711c647247926ee116954e862b57d41a04313af5e4b741b397af25ba0c4c1cb82d70a2e0d3a189cc5109221cdc5cd86e90d9a1c141898c6913760c541658c4309be395445a88ef10d22254462941f06125afa4ddc70518a20c4c3bf8c6925ba5ebc5cd89bb13720ddc5a883670c621cec9c686af0d824b2c95f92eb0a4d223e1b3938c862b31441898c6909224b74bd789bb13720c5416883672f7a0d3c380814f18c25ed49544315862631a496e97af137626e4b838c610e025ef2189d2dd2f5e1c143b88c630a7e0b2c62184df05ae5f4c18983672f5e4b7426f8c630e6e2e6c37486cd2eb60d345a8823115e60b1c1548e23261e59c408188cf2e950c4e96e97af17361b3418a8307062653a444783b306ce) (ReplayFast.packedGroup 6 0x2bd46368c53245630425e8c31f17a15dae36f8c6aae231b7c357971111b64af45a98b9d06262f9ca30814f287e48eab88c6df16a61b7c88a86c70e9255fc1ab86af2eb62f9aabfc313173952c6372861d0b4e55fa88ac6df0dba31c267cd115119533c6202971099d71b8ca5897c099d333ac67c85a119e1324e6748c92aeb330e461a85af1875295652a831314894ec622e8401276157b6af685beaac74974ab18e46a7ab1b4427486e327a95cf61f683ccae6b1bec398571581b60b3ab60c3f92d815c4632993a6ae07191c9d356cd88ba47f2b25c4630c3a151c46e8744aa131b8c3ad54bf8d2a1d12a57c027005605a2985c0bb08b1484e34786310ef50a0610781bf050207b28f3c1f92615353e3df87eb2a11352e04280a890cb0fcc01f804b01ae3b4a2dcc13301ce16e2190c40708ea10ba18fc31f2c9630fc53794bf190e517c5f8870505ae1b74bc08c1918d213a419096eb06a6585429b8aff0a66088c5ae8c2d0c5a026c1658401259a195c6a78d4b24250c8618f945f02c62fc218fd64b297e321c38297b718ba5b34627831f0836149a18fd4bf190e1b74a2f8bf105ae30fc26f8a6f2c96277c4ed86e90e0a31a43bf866d2e0e479c931831d06420c7c17f81032e06216c42f92bd10ca22249a594af0a8e15241ed80d126095c1e26f88cf11aa4a6442e8785287e5c0c0b58548ad9b592ca5f8c8728be2fc437496cd020630fc36e82d705fe0c7462e91e7119e4a64b8356cd98ba5c44b6651e78d9a479c634571190b64af461f8c5d2e0f4d2cb76c53d18595b3661f84910d9a12bc2748c68ac9752fc643945f2ab70d9c5f8552983be31eaa93c6332c2a1b0497592bea7db08dc9f6551f892a4c5a996d5bf265a4f7aa5fc7050e861deaa55d3db033a5baaa33c1512b99517e19d8313187d510699394a4a87b100c45852bf8e824afa9dfc6d12f414e7e1f0973ca71b05dcb7653838e7e5c52914c73f24514b6e062952680270f5c009514f8c5e5db273bc6ed277d391e3699466995b1b449bc4b898c665daa5bdc73b28812da636992da916718746564849808e54a241ac1352c95205e365939e8beb100c21245e796f62e241db8b688b9f0fdc24145558dfa5d622a9c87b1102231497185f5067d124e2c696cc873f06fc0fa4313a97e0c4c2478491102e14e462043138d9a1ba439c82d30926502c3a194bf0e0a0c4c16584e90b9e154c2f385551cee1d1429688e10836217c44a84ab25e61c341f0831f073e20d444185bb0cda1e022e7c6cd0e72502c46288e12f421d1430c8a5f2f922992249c8b3102e52fc374870505a60c4c16584e9229e124c2e78780892713a473b85ed0be6179c40b86e90ee21b743a887551c8e4e0c8f6884910f622ec46384932ab64e341ac943d2836547cbea543d95d21494578538d94c2149452c449398ae29a4292835909262be29c1c4e91cee1d5472387710be6179c2a9855114ca31b463586610dfa5e7c424887b1112231cbfa8c530a4a30428a7c4e91cee17cc2f3855114be313462287710eaa47b49c68c491c8e21244448c412fea149460548b3902e1b3437482d30e72230c46788610e12167445987390dd20b4c366879510b612ac1ca88c510f6453c36e938314ca517c91dc53918a522ce39c86e905a61b3440b88c510f621848f5914f0ee222ca8a7c7390dd20b4c36688c510f629b4a2f853918b522ce534945f0a72315a430c4e9278d173e32d873d0aa2154c73b8c7118f218bc36f86fd0b86453cbac85950aea173c91d98010b1e0a042c64817a97e0cec40b848f189d205e40b943d297e1b3419d86e905a61ce46278a6f1832137c459862f0dbe5c1c2a985e70be631ec2e1941b23f62bfc1ca809b09562184213545f82a250fa40bd711287a18cc366833b0dd20b4c39c8a6f102e321ca0597a12e6a31ca40bc33b28be3174205873f13c22774a1e86330dd20b4c39c86dd0a4a5e04148835715fe0c4c11394ab102e4cf419f8b5d029e5dfab88d4bf0676313a249c6cd09265c449b55789a532231a9c6c6370e7205449c644bd8092011425e573591c21b7c8b1c85f112a458ab86c6372ea15c2e038803d007601bc19782fa908f211c2a344cd87361332b7dc8e310961332b65c0750905133622e84ccaad316bcabb9569298152fe29994beaaf7221c2a3554fa5be4cf2a5fc53f297d530632484630ce152fe19d945f18b94e3624891ed10f6144436d85f32719517e24886cd06761ba4169873914de0544a2f8c87062652ac43d943ea9571b348f688c50aa231caa3ac631057608b41b58268a8bf054424887392f42238446d9789118950f6382877ea853118c60f51ed8c6e1b6c27486cd10be22548f653d1872a16749be538d89d21244366967127194cf6169933ca71b1e54467885b23db517c97948b398e622cc60c51eb8aa252acabb512981ca51d262ac229067121e630f887898471924231970c93772004a60433b86764b9a4d2d32d0e89205615d89108e170a7c1c1433b867623b48f7870b0d9a2052385c9bb2a9e1b7419d88ed23de23bc44a89a50eb21ba4382831325965fec274870d0e16149461197e52ba22ba4a1e8af498471ba447691ef067626ec18997fb0e1623bc44a84e90e1a0c74979859d0e0a553c36e8759134a4b2c479878510be23c431b975122c65cd4bc991fb0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x5bac16b943b12324e2a36ec62329051b6635186950be2179440946a790c2347426e8d068b6f022c01e803b0601137e0458071007a00ec037965a897b022c17e82f50605124e106965286131bf4330855509261652045c4bd0e1e28e440f808b0d8e0c249e344bd903e28e49e386d90a82207c51c870f09be022c36e86c7097a31e49568c2a897b1b7438784bd1472207c35397b510f616dc9a58c2a8b6f1b74a568c5a897b52b440f870f0dce28e426f86d901161b7436386a70a8216dc69184bd0cc25e8a2dbc61b2ad230aa25ecccd26963432184c48f0dce137c39986233026502c47188e111ca225c42f8869112a1e141cc91e3097a12ec93196bf0b6e0c243ec4d239a464ab466655638b5e168463a54b1a9622e8242bc85717c152c61898bea90af0c4c5cb470fa962215c51c881f278e52b40458a393026236c95e88e1103e1b1c620934b0e1d52c629f86d890af1b6436e853f189916d65f7831317490e661cc85b50ac91c3e274849110be12ac1cc84af25f24f7cac9938511b604bc44392bd26de50fc068972901ce041c3da885708da16bc38748c986b6232496fd2df26994ab637383b70c9e4ab251cca39295b14e436c4a398db230c451c808b27be236c95e94898a8214fc60d951f185d4aee37392baa8ef1964ad44b6987de0f2a44cc62511322da29eac1bd047d4f2e1249610a77f0d74537538781ae0a24bb946d98db2207c99fc31f174d4cbe1898b908e1f13a4c0988e110be478c4728785112a238c44b862325e61594adf870f0d361ba41cc8203095e1f640049522a5f70ecc2aa528386ea4a0a956c5a12ad94a0e1bb8b8aa4cb0ddc7114bf797ee0cec5db523b81a603341295115a65e11b267ed2bd27951b6636e86d90eb21dea5e4d34b090f121cbd24bc38a6e2f7259cc537169128e636e8c3c93fb1954a9e488d8dc65f04a449576903f2ce451c808b103e44544fe86d927be236c95e888d23c24b9c5e4488d82a2223259ccb390a6e207c4fe8a39011644549ef88db23c21bb41ae86c724ca4db467e4b398a6628e4045881f13fa4f7c46d91e125ce2f0a4fed23b13fa28e404593df11b64af436c86af16725854bc1814f287e316259cca39103e022c9ef88db23c24af436c9283167219543ad86ed189614f42998c2926963162941d2b316b12f0e36c8bc2a4f71bb455051fd8fee1d8240fd1fd103d226644c84cca4bf1374a3b524d86b649928fec53923fa1b6462c523b8db22fb28fed23b0db228e404586230d8e47f291dc5410db230a28fed373187546569c4934a8963465488f442788061244312839b0e6a1544ab1925d25f221f443d8897109622c442f8b69084e107c32684b1040a0f9406681332bd9279e30d839b13ce32b288ac6d914d5342e3778ba299fb1b645d848458c360e6c201925d08ca2112600c6ef2f952f4637693c896fb191c3b04b6385521272569c4632a6e23748fe4a398db21b7464145b38b6655ba4fec6d91875279e941971c903f1b64642481181ce16ee097924c8a9b0f0cad4408b8db21b7c0458c6e86c31bbc93241558cbe48a2045c08b0dbe30d2045d11501161b8c0aa861d2a6e236c8f092c082ab0d8404586e3222a4f240aa86df0d8e1aac63686590a9a32b4a1085bb16fa2d8c569927b147116ee88a808b0a9a1b1ca108cad0dbe1b8c9e486ab2ed9153604586e3222a4f2436f8c530d8e022c3719115278e13a447088950e1a4bcc105885f23c623943c288db23c2055436f8c6d0cb215ec35393d50eb6151cbcf81350ca603441f285bb1152018c4f3852f13f90d8688a808b278e1954371881124ee23b43c195370c3a18642f594490d8e5084479878511de217c47887f509d252b438692f3041616749e481550dbe1a9c1b08313277e2ae499f933108b6076c2a6827b026a033c91d43618d8e478c105859d0dbe1a9c5e8933f2662116c0ed854d04f609fc09a80cf056a010c3fd92ef103e0f841b0817909652f465928c0127f2342a408c08b0caa4f1c27491150dc605542bd86c706ee4f543ad93cf11de23b42a388950f064bcc386953704160f9409a861d0b760c8c45488108117022c9e34b1d91ba1d22553c4330a59022eb8884e9222a05545e886610dbe1b1c35383310a7e0dfc29c93db154e4e14ac988870116151a553ccfd154e2c74bcf938697a31b7c5e85221a4be32b2340c6810c2d2d1632a822906ea0d743ae93be82ab055436f8c73168a1b7c88a8c6b0ca21b949568be706ea49dc476878324414ab636f8b4518d64ab41bb8b9ca55b1b9488a93c90d8e1b7c36e92ad18a64bec9fcc1632dd548ee9fc922ea3c700d401c84b282ab4f1c8f18154a4434efc53251e38dbe55fa3ecc5490a8e04d4068966082ab13a488a86df0d8e1f640aa84e9222a1b7c36e86ab17ce31b432d92e10a92314c4438783195a54dc608927b25f51f663ec86df24751f6627491150d8e4e14443936f011703440454155a96231aa045c49102aa238446d885f257a12bca1f812f02d6022a0aac49128925084910887b10be12bc0bc812f035e0d8441287d88117124447088db10be4af4257943f23c6039c083808b02aa1ebabb5c633257d5c4636f957f17cd2d169e386df2e222d4a51ccb45277e28e2b88d7112ed61b1c88a84e929621b9436f86ab17a24f24326875b11da1e0c65694212edb) (q (ReplayFast.packedGroup 6 0xc3c6db4583abce373221fc5590aba09bc0fa843f070660ac700443f84de160c21f85590aba07d4a948db314de19446e680db2dd65bdc0db465182da34e22c1c9e113ba60b221fc26f0ab260ac2ac855d04de07d4700949d068a0d5cb75855918f61bcc328933f0aae31cc137855d03ea37ec69486050bfa2bfc3bc82250eea321c9a688ad11c61fd4450827f269e160c2ce843f0d1e30b429b847518ba100c60c54a18a463172a4ec60f0d8215742ad835302be056c4f089dd0061526ea4e8dd0a6eb1b3c9ba4779af4232022e0c5c10ef234962ab93e08ef3170453f948d0ab21de469283f107e631ec984949b0a8a31a2692d5ef0b811de62e095ef0ef2028c2e08a7f291a156403c807d00fe0fc41978775059e541c9838c9b1a494c26ba18e64a60f4c246ec47798b824edc2e0855727c21de267bccf707ce0f947364cf7a94239ea3bcc7791417156463d47798efa170453f948d293633dc3bc96212e851de61ec80490cda29fca468779266e17042ab855b2bde0ebc20d8a0b2a024c22505c1370a8a03445059306abd3155c2ad95e8ae8739d42be8e08ab77052492853099b9a15f46f24df188360eba67bc77d0cda29fca468779266e17042ab855b1cd6381c6f883e7008e00dcaf783af00f20fc420d8e651a8e0334a8393091bb11de610b855d0aae076405181c50b820e54c208c8704db188c367826d27bd17062e082ed0aae1de46394c9787c20f9c72f48a5829a1cb41974779b04629fc6f385590ef222942be8c7a94ff15642ae95b68ef329fc3bc4bbd8ab2156c1e6852f07951de63bc98230ab2156cbc9852d16ea0fac23a83ca96eb18342fe843294ff1704c1187552f25229672d85611be1170653f82f10ef24cfc3ba8705304619b4a4685590aba0cac0f89337305238fc6f68dff07c21584add88a50b8129fe36086ab060660f43bc9823291a18342ab85fd0ab2157490e821703b2610c34682bb2c1610cc53f8cf7177a2dd464b81df304a382253fc60d0bfa10cc2ac984514fe60ac6bd4a7fb04e0904b1e817d14fe381472f8e5d008e07fc099974294ff155c53f58459a8a35342538d2eb08715742ab82172a960762c20c55718e560feb1c868eb047608cc1ec72d029a60c6197807f0a0d608ea468e631cf6608cc18583bb05a5852c18d83b291a39ec7318779307a60fc1789830b07f52342ac855d03e2383c30785fd04ca0aecc15583da91a393cc1d85570aba07646fc8aff049a3552c1dd48d0c1e17f410b821b1bf2389cc1d8e4f04ca091c57f583ba91a39ec731948d3047608c1778d90b07317f4307967501020b0caa55831b04636423bcc7792f4632023bcc55d0aae60c410b81d901460bc4a468e631b221de439698231cf560de10d968cb0633204bd1948d1cc660c461f583581462bfac19c17b1aa960c6a469833306229bac19c2ef1b22129c73d8e7d0e5a1d543bb5831a91a1b0435583031c9e24646e481751aa960beb0e8de4b05b056c0af9286a67f4cfc642582baa522d72a46c72b29194efe5f893bf190d60a630785fd190e29bc135835f15fd609e7248e3f094e35fac12ce05083a34e2a94d529174d608e2538c3eb0432fc41b88ba6957b0374a834a7f957a2a741cd8a7ea6934d24c0fc17702da35dac0ec5570aba5e52c0dcdcf048e374a4d2ca6f2b3637944d28e7d0eaa393ac0cc6050bfa1cac347539d9a7e38fc20e8e42a7374e749cd58179a6a373c1248dcaae9b15742ad806d2e99605610981eea6934d246bc57fb87f64ce2bfac07100da0b12bf8c07900ee4ce2bf2ce251bee09246a857e38406081c6f457e18d661aac3438730afbf081c06782b4af97099c1b657c99bd2158470f44cb8ab2156c26583cc9bcf379c2b08e04ac3b58746e55679ac92374a4d2c35702f259e4b578d908acb26942b257b78aae1564bdac07900ee17725b4c5590ab62da2bd1c5570ab231cc2cf8c7aaf432d741548afeaf37155c2ae825b2f2b08540ec562bac5639f264dcde51936373abc9cdf70ac23982bc5c435075d51066eb8d451b7a03240979440aeff37c473585611cb55a1607b9684a5db181430792ed25415dceb51976d87ee1222673cce718c95d061fc9338a8735e2ca1c4ce7a78e339a97fc3f725fd5c4685f90d704923bc2b5fd3c718c959865a782a915e1596e31d85c50531564637186cd10c233f4ac85653a1f21d54873557b8baa175c040537995c2026c5295329aaf64a643c193290d2a4de294ac65d00a2012c2039294aa3b1004a8e55a98ca65422ac9c5c72e6155fe5d2837116b555be3aa8780935326a44d68080913b014444e556d8c7e1d5a68ec6511a3955ae32a9218a9f755cc46d54bd82ee3c8a18ac4952fc60c541a088ed2fbd52b61f583cc90271bc4409543b81161cfc30684172e811a9624786ed0d49502e2a8979aa717035c16648ad8aa2188c456934c8853236c3a54421885217a421053398ab2155c2ef5219a4324ce434b94bca67349dc3489218a55b0dcca7d526b8c3a1d1a931c6ef2ad5478e1ad862b044e206c47281510e8e1a5c19f4d23829e226a68ec371267a077c99c827a9a1b022c2c681ed04220bf2683c21903b1333616e823b06a928e6045830305fe085c9fd4895a57a4784287850d0bde1a6c93b481fa3c24af424a97e12509204e327926a8fb310541c9470f86ca) (ReplayFast.packedGroup 6 0x1cbc3c689431a9739740668d449287079c6d180e512861ef41fb83eb1a96397a6c9c1e30afa00541de494383ce368c3de80e50d661b0435c85590d56250c72f960926ce352ea678e5a9287079c6d187bd029a535c46b472f8ab2156c1e9865112861cbc73183db2c0e396a397c21f0e5e5d024a1c3d30d661b0435c85590d56397c1ec96091b2519462ab85590ca239723fdc0c11a9519461f1960b1cbe1cbcb4b41e7a76604fc70281e704de17041398d6b1c3e035c328843f04de0dbcb7793db2505194610d96390ee60b320f3ce050ff6079c70f81fb0ca2397406982b30fd3155c2ac866d0cde398c39585d88ca338140f38e1f03f6011c01a8559243e398c71487e90f1a033c06286508fd304bc55e8dd683cf0dbc09f8e05008e00d4302860f0ab2086c0f3843f221638ec731832f114a07fc3b98e5f02661e3405f82cd03420a920f3c21b06de381402387e9006a15648858e3b1cc622940ff8e5f02661e3405f87eb1cba1a34c1b82cd12864f6c72d857d03ce0dcc5f449438c1e15642ad83eb26be0f2a3f5c0d1018e19466eb81871ad5135622a84d507a106560fd81ff1c3e065473141e1808e07fc3c641958aae15643958d64831335ac3f58d4b29c2041a05ac0b5032a0c3c0c48da2832b07846cf8e630e0e06520c4c189030e39442e08d6a83c3078418e86b30d562e8cacd873083c3036c05a826f043a1a2416640b5816a04d409c8dd7032b566c72f40b5816a07846d140b5a4fe00ec07794912516076c302860f032a02d432882a5165d19460c38d450192375a05ac04d007603bc943808303fa011c3288dfb016a061c6de8d451286375c0b692c88ca339440ed80470c0a183c6b582a50ca2250ca034195809a067c0ca9360a92349fc01d860d0c1e0c3c1858da31ca201340779287033e065404b53b383463942945c5570ab20f4c6cc8e632c160f6c06f868d244e396a93fc31d1bfe396636086ab060138ee2ab855907a638a46cc8e629c530f4c64b83db0997132c72d4dff8d821aacbcd82fe9b3f1c142ab85591ac907860f0830f03fa0c8a0f0c30f100e1eec3f381e10022045a6ccc21d0d12177246fd79b303a38fc120817b01391fae3f5819d11bd364e9b38e5a91bf038c6de80e701da36146d1803b009a4d820f0c1fd061e07823f5c6050c1e1fac41bc2a51aea0a823f5cd6b1ca2170404280c10ca21e9c3f580110ab215740fa8e05106e368c07283171b0a07840fe81f91c5e0bc46f7483781c601340cb8dbd26c2039c01d8d848db30dcc59f45c18ab2157413782790b8119462ac855d01525a4413785c183ea38122dbc5a12c511606302860f0096013c152443f974e10fc1b785c10c1e1b042db858106e22fc44f0982d06a916065ae8581087e0dbc302860f0ab2194490e829d303a0aec3be46518db21aac2e086c105fa0d5c2c08557190e31cc31186cf106e0a9c15d8c810ca249fc93548378db2183c2fe82668db3170436086ab06020bf42c0843f06de181430786d9009e35d41508dfb0de70d541b646d98b821b04355830105fa160421f836f0c0a183c14e82a500961b62322c3171b3916062c0955b087e0dbc30786c1069a2fc22c0c43f174e0dc4051836f0b82181430786c10aae15643558c7b18e62d7457f933f0de6189c113877519025ac4bd1864505fa0d5c3aa8a6f106e226c40c88a11156160241bc60d0d7e053c0a894a08db337ec46f836c887f10fc5d345a38d12366221fc43f16ba168c4ee89a48ca3156463d97a31b25168e2ac8c7b0de6155c6398651190e1b3c31187330b460a9c41b83570a9e2fc4169934d11c6238446d88ab118a483436c8339044e2bfc15d8c812f4619ca6bac5590aba285e10781f0934b37fc02789a48b07160c6e849a58c0a183c1bd8a171bfd168e4d285a31c7638a4328883706ae10fc302860f0aae15642ae8c7317e2188c36782d31b3e0a7c0f88d2903ee389c6ba877d276619b404493f09b3f26942d181a51b3d38ee4d286c10b8216dc307860526ba37fe360983a8b4719442ce86c10b8216dc4d28837087e1acc30285570bfa1aac6ff8c73267e3964398877d0b4638ea72cc59d0b821acc2ab86ab18e64cfcbe493b70e6138ee9db868f104258722d1c0cf041216742e086b30aae15643558c7b18e64cfc4ed89df13ba5e8c6ff85a30e624c6c9db81352bb938a63288c869bff183c302935d0d7e1b042ac855d0ab6487417b829f053a02d40cf8199292137ee01d855d0ab6023407880309b3f1814307829d1a5239624d2c43f16b9194641b80a306ce369432883830ef20b1c70d4651a67e36946cf883706ce028c1ab85c10d66155c2ac86ab18f631cc57f8a6f17e23204379859f044e0b4c19c881911424a2c0ed830f0ca236644d287308ca31704302860f053a0a7c0cc819f031a34c4328816d1b2936963ba933e9b3f20dc2e096009b335edcb4f4d298ab2157445dc21303e120de41b8e3b1176068c6cf4a0b8fa206ba45dc5c11c521b042ac86ab061e37fc90e82fc906f282c21f85c10c1e1b042ab85fd0aba1aac17e81c516ba31cc694859d1a0e028c64386232b7e09a4bc28837054e320445d8d938c8a19ca694c5c10d821aac17f8a6f0d664cfc2e086ab0e62051c30786c11a522fc4a6a83529a530cc41ac9835277d22b66cc8dad0afa3692328cdb31b26))) (q (ReplayFast.packedGroup 6 0x51438281030a8a5d8c6eb41c781d21c14397877103962b12081c5570ab23442074c0e90e0a1dfc0748705020639840e3877b0aae15740518d071bde1c142ac8d650eaa387c71f82471445071e73081c70b8103be07792868b835f14074410382063982265c5570ab229da081c0e90e0a00246c2860d0bfa040cb2a83f70866149a081ce6301d200246c2860d0bfa397c64b87071c5e079c0a282f11bde58bc10284cb020610ca265c0e910c219b429580a30b82132c6eb81370f2212d42a1843b296a1eba265c1b715e6132c6a24791826e1e440648d448b8319b427785c11bae15143d7ce5d0d1a387c3cad3cb1a8917060db8d45017e132c06d92ef1c3d03a673080e909ea1dd429444f58ef60e6673087551c7e29ac1468dd7030a36f40ba8d44820700ec2ac855b08fa11d42a183cb0206582402680ef032e4d82074c77f01d210fc2ab855914c6299c5328a690c9a4b4430d859f11e2398c45597b72baa1ca433881b71cbe15146eb40e9873203a43ca85c11ad6012c0048d851bf636f427a818f1bad1e5635986ab0e621cbc0e5ce6100123614b5787550a4e36f471f81cb02de375a397c5291cc117060048d850b820bbc71f81851bae1ba60bd8d448b8300246c28145014e00ec30786c11b7a054427a8dd7036e064403c807700ca036c72892ed06aa0a6c70f8277167d13d60b78e611c7e13563aa877c82071acc35f854303421362074d5e10c0a18342ab85590e521cac72f8e2f027203a472e83e309aa387c99183ef2a02396c6eb8545020635ac22c9640820739740688103001236146fd84f51b7a494c0b782031c7e5e6c6f744d59cba15642ad820701a617046b584f524a601240228e5b09aa368a2e0ce5d01a6081c021925309eb00cc6a240e982725754bdb95e10012361401d85570ab20fe491387b901d212242ee8e5b1c3e113410c804907b235acb1780c524a50e6673083990a5113c634385d889d71504244439987322982265c5570aba01dc06d81d91c3e09246f743999cc2071e1468dd71a8a06146de8175038d072e00481cb1b090a366a2817b038d072e30685fd028656840db41c78eaa38fa0cacdd70327050c4834189809637ea0c0c1c504d9046e2ac855b29590436278886109e902d60f88e04813b145c3aa85288013351404e800902e205dc6de8dd70306065404e8009016a05c46de81771bae04347028e1f1c5e18143078e51053a09cc1858b2e821b181430785590aba060c0c082a103e902d604e8009032a38bc2ac855d1a8a05dc6eb80b5142e3812081c0470086071a04ec1951c5e040c10382031c3e37fc6f74009801206547178131013a368c07281071a9603940228e5d032a38bc09880350ab2156c3d787b50f764b1c1e9960b07ae396c1e684b502360c3c6948e04813b065408186c10d560c040048e5d0fd600d408681951c5e04c40c98d6b00861e3498c81890f6a040c302860f0aae17f42ae8dff1c3e041c0058d45013a0904683923f1cc61a3c702829f0cde09d451e419383121ed40ca8e2f29be064c6de41898012352c0c441c79ad638140d8c20f033f0a249504189806a002472e810d032a38bc09892c7008e38140ca81030d821564355921d060104361e983e307ae132c72f4009832a38bc09881030d82156435580091b7a039c18081071bfe1ebc70f87a3021a35ac90e92db1c0904360048dbd01ce06547178131020e1edc40781030d821aac18080e90ab2548c90e8e052cd20c3c728819f1b4503ae04380cb013900260048dd71a8a03ac0ca8e2f0262066c6b581831ca217040c440eb8182250a004c0090186237a004c1951c5e04c400481ae81d3155c2ac81f70416081c7318e1f0d160fe42ee4009832a38bc081854f1a5606c46f78dff1c3e081c3ea880b0fa61e640988035020e043419483230012039407580e90dd21b343c78da3118613ac71488cf0e1106c63ea880b0fa61f743cc8131006a080ca71810706520c8c004801101d603a437486cd0f1e071c0e587950c4e22441cc41958e5e387c0d88dd7019e1fa409781951a8a0a34a6c41b1957a06c2397c1b101be1cbc3f495071bad1fa60bb8d448e5f351439787e9019203046eb8943830235aa3f4c72f032a4c643f4809d010a237e0cd8d6a8fd306c412086508e5f06546de8d4502e2039c0d88799020e04cc0938e5f2a2e368a328c21b01be1a3416741e7808e29fc70241b18e5e194453f8e050362387c0fd804703ce00d46a2828d28811cbe0d88e1f14fe381401a80471a9607ec3288dd7025e39740f3872f1ca21fa413a81991ad51fa672e87e903ce4c6a397c1fb008e09cc3f4931a8ca3541c0d88e1f032a352c98c80d51a8a35ac1468085013a05c40c28dbc851b155c2ae8241049252ec6f741f99c261e9a0d8c1b12b76375a0d8c28d1ad63514042819514fe38146a5804703ce397498c8035025e237c0bb8def024207e43c787d50f4e02ac22e81b0851b00d453f8e051a9619446f781f903ce011c1468dd7025e1e3c3ea8d4502ee492a328c04b0436065498c85570aba00f40ec82ed0482351471f817d29b259940938dbd2d0a368a146c21b032a1f7453f8e051a96079c6f781f90ca20a3472880350302061c6de8da301ce049c18b88488ca338146f78241290d079e1e98650832b29fc01a8e05008e079c6d18127032a) (q (ReplayFast.packedGroup 6 0x13743e595ef1ade01ac03f96852bfe13649848d04816702cc0cb8da691bf349400446e982b205dc00488492bd20324b3e86e9010e00cc2ab855b29e21e6c6f8809e8fdf056406480330c8a002442495e90aae156caf783af27c201f420d94d52cfa021c0b6809f0f361fbca788e670a8a39923f7c7ef04163272424c0092c422122437c5570ab221bc99c48d188fe5eda461c2090402081c6fc82f11c7121bebf085dc90cb027c09080871ae206246e148559a6e0bc469e48498012155c2ad85fd0c1a5e2a3f7c20b040a38cc1788df281df013407747eb819e032469d47e98092011c70347af8f5e39a2322c137044304d471a41ef9cf6578c73541e39bfa191471541b98d1a1e020cac1f50441056600487e902b200242ab855b1aba5b6c0ca419f8aae15646cc4195ac4206546e585590aba07bc9db8ddf0372373c0cf81e30fbe605cadb94871b99078e0c48daf0f36155c2ad83af1a6a106c04394dc8373376c0dc80cd1a6906e60ca81b101ae07bc0258dcd008e37946ed83e51b96081401b87eb0f261fbc0dc8dd11b9a3794102855727c2596498394cd1b2906e66f283e51b9608146e68047006e1fac3c987ef0372183c10d924307d237640f1964d04de0bbcad382c48fd74edc6ef812d2cf507be6f28ddb07ca35e469a80cd03de1fac09881331ba221946ef47eb832a372c0d88dcd008e37941028037007e155c2ad878d26321fac6d78df12db91fae0d88dcd009615742ad808d2d0a00c46ca80e310920c5c0cc8dd483df376c69a80cd1af237941f281951b96081401b804b007e1acc302860f0aae17f42ac855d0d56373c64d868f302e099c592893f164e16dc3f596851b2a049c2d8826f276e1cc419591e703de37323f5cd352692289a0cfcdd11bca1acc35584db0e0e1cc40cf41959bca06546e8820b2c42376c1f286b30aae156c35593b71bbe1cc409c8707033e37fcbcd981d031234d46e98241075e4f846d780cd083637640ba804924b5067e30285fd19361a3c63e41959bca58846ed85570aba085c17881d905da35e49db8ddf026600d46e9824107ca183c2fe8d3504d203340be94d903c2067c6e64159801205640ca80090fd35404af747d3824e44a23e4c08527e106562ac843b060a376421e87c882b3056400481950fa634946ec47d3801258842ab855b00125b6c05386050c1a155c2fe85590fa6050c69284591cd62a24543859f1516494434747d39a4a361c73585570ab61f4ca8083aa8fa7351c01a86e907ca183430280a708b2031c02185570ab2106c09093b715122a1c3cd8e670b4a04cc3c746e98aae4f84732419582b2029c004803f0d66181430685570bfa156435583b3032a1f24374962108b239d49db8a89150e24242cf85a115162a34398868f2a0223423e5c5570ab60ebc20d81211a911ede2ab85590f6d1f26b108dda8f6f1a2c99147af9cf212dc6d5479186b61d1a0cac1590c1a0ecc30280a708b6116452d4159801205643c881948f2b188c36792aa832b36bc02180a70d66181430685570ab61aac69a8033269203040ba93b71bc2374c6ef95e91a4a0bbc87e8ddb08b237641d796db1ba21cc421e841b1bca04e438381948f23056400487912bde01e4b2e47918012029c306860f012e00fc35986bf0d821ae4355818b02024d94ba6872f80ce06da2b2c6cf0c4615920acc18502b11ba62ab855b2db505660ac8d791a6a05f46e9809d1bc106562ab8559199633242cf85a526090566004815781e257bc03e811081d307c470640b58d661afc026805109b100260048d850ab2156c0748509032a398428b8dbd016a375c0a181590a6e063c0c583d11ad6368c72d808901da055c3e487cb0f7e1ea4a6788551cbe397427ac3f709fd056629980e8816b03a429980091b0a02d4ada8da2816b02d472f813701d2398428b8dbd032a14242998159177a396c25b94c5010e35120acc0b51cbe06540ac83eb1cb612dc52f415987a602d472f80e91cc2145c6de85590ab639742a284f50a6e0f441fe40b581d200246c281470a6613fc0048d852cb2368cb0180e302b21c1403f83fb1cc602d43968e2e816b15642ae820b2aba0c3c05a428d8d1a542a0cace6101d2145c6de828d001236146a2816d03290a36074828d0a2e36f430685fd1a8a10cc0ba8e3f0b831d54296428d851a375c074860d0d7e03ea146ce6101d2145c1468dbc89eb04dc07684f5021a21bcb0c44f58ab2156c25a84b72db2396a1ccc2ef0e61079e13b93f0838f14cc165415982b2071c27a415982b2375c0f38e5b01d214cc1658e5f10c2398407485171b7a00246c296591b4612dc548828d82da35120f3c1591bae03a40048d85177a57ac1f783eb1cbe398c72e85451a2e1c1c71782ef0dd238fa0e5c3f72ca905660e380e90a1215642ad8537031e06140c8818b0a660f446b58dbd1ca2368c72d808901da072c71f833502b21f243e587bf0f52533c42a8e5f297239720e5c6bf0c1a586c07d41c78a7203a60e380e90e5e1dbc1cc41c781d2155c2ac8705038e17643b8872e838f1c140048d851cc6071c72f8c970e0e38bc0f382f11bde58bc10281cb0b822b1473080091b0a1e040c9828d1bad17060048d850cda1a340c98e1f1bae04dc3ca41cb8012361473181c71cbe1c1c71781450e0a18142fe8e5d307e00246c287071c5e) (ReplayFast.packedGroup 6 0xe1425b83bd1066210400896328b07086c302860f0d1a441c16641e380ba03042248d95031e35620c6c79908e21ba4322811b00ba03042248d75031a078c35986ab0e62160c6e841e383c6064c72c45838ab2377c6f293070e0e2f4a0f1d81d01461acc23886ab0e6206e20c6cd750d6611c435587310c8a046c2c1818d03c616f6c0e80a30371078e35986ab0e62155c2ac81e31b5236b445687250b79078e35986ab0e621f2c3db418d9aea358c0c681e28f97001c1ca8557061e381c7078de7096e1c1c68146458d661afc32284d88f6f38d41878e0a8f33017406080cd0892376c0c78d6e8dd3017437480cd0892376c065959b1c411ba605f93570dd11c9600383950ac2379caee830f1b2d1ba61fb805d0196030422480bf1aba373c226868d0911017602e8d47089234d4af5818f1a5a031c6a4811b0c8b0facb04405d889234d402e818f1a59017602e84491a6a02fc0628d3b036e1b0435581490f31017669884491a6a050c02e84b5096e35343228d2d018e13d46a4405d80ba352406386451a5901762248d35000e0e14698805700b6191469680c51a7611c46aa81851a6603b408c87c1107e0ef42be805c8c8b11240c78d348893016c00380c901861fac5608d2d08e206c46aa8d390892351c1c2857d0dd234c40cd8d3301da191439283bd0f8a5862392c4491a8e12d425b8d4d07ee051c27f464581921ba4698805b1582030c69687eb036234e42388d550892351c2be8645000e0e1402580bf0d821aac6978725096e35341fb8ed30f3337fc18047258e4a235a322c0070aae156401e8645141d1ba606480c3034234b2322c5611a6d16f63838d2089e3111c25244498892129218ac6ef05a60c52252c5590ab61292238c3f90f6d11ae3f6811682b3155c2ac84f082af15642ae81f703e258c2086c687091102ce064951328ca1fba02ecd751a7100261ed92c6800f00249db80090aae156cb6d80b3000e017473d81ff14fe382a02ec007021a07fc0ab80b300122124af4815908d638242a2805c88d729fc059405d80ba01640fb85570aba29fc6bd8d39266e0764120817708d504360ab800700ba01640fb80b300122124af481590aae1574b068d91021a076417682411c9e05e46aa846ba9b25ada0daca7f2c61055e00380b305e2043653f9336800f02cc00488492bd233dc0ac80071cda04340a28d4d29aa370c2b796591b51043600388df1cce04340ac8009109257a473680d11cf62acc6c5803529e21f540da8d4c821b00242ab93e101660c7432280071a9a056400488492bd239b40688cf70b5a043420d95ef02ae370c2b787ef1b521e6c3c796591565055e00488492bd233dc0038d4d01660c7432285ad021a106c0ac8e6d01a201f4a6a8ab32c5a1e340bb93190f321f2a086d64d0011001e00488492bd205645608159000e02cc00488492bd233dc46f85ad02ae04dc2ab855b021a00d43c69319075e002442495e902b2151409b841b1a9205dc3748121033635ba086c159000e15140598009109257a467b88df0b5a04dc18e85570ab658b40a283af121219146a4841b02071e3498c87ee800f00242ab855b1be2002442495e902b22b0442480092bd233dc059815711be001c2d68159026e0c74086864502061e34031931910b21fbc2358d87123236fa235d5e908d60bc40a295ef1212535403c807f08e210f46d88d5b0cda19bc6da82cf03620b341208db304de16a2235cd891aee10f40cd8d56820716b40ac8137063a1914031885910ea22a4081410d90920024af48cf70166055c46f80070b5a056409b803500c61e3c42c887511521f540da810382b204dc00495e90ab235246a38471087a19b43378d2d1a76035c10d82cf03620b3408681030482028c69c826f076e16a42de826d1a3506d60ac81770369001e2d68159026e0c7400495e9007e57bc035807d158219143c68063263221642358e651a921fbc4848dc102ee027c09080071ade12dcb428da68fdf05b4b624645806a00dc01988551a5d16b653f87e881cf05ac07341578012155c9f0815900122124af48e7501a2583409b8cf71cd601246aa803302ae55e2059c64501661fbc6aa40e781ce16b23f7c0091092191405986b30d561cc40ac95e91a9a352469e87070a8a3192322c60f0aae17f42ac855d03ee1914104820b040a07fc7088deb1bfa0764bcd96368c8b07dc2ac855d1c7207f40f88e0e816702cc0ac864500122124af48cf70fde055c0ac80c9006600242ab93e110ca39aa0abc159001205dc0b68d9102ae37223f7c15900121fbc48f817702da35f40ab8db6923f002442495e90fde02cc0ac80c90066191467b8d251c62219602495788fdf02cc0ac80c900661acc35587310c8a00242ab855b0fde247c6c595ef075e4f8403e841b1cce5354a788dc30f3605b4432491f8e0e3192484cd8929aa37023f7c0b302b2032401986b30d561cc43228009109257a467b81771a4a1fbc383891f2af11fbe4848e66816705643228009109257a467b85572c1a1fbcb1680b31c6a24249f08e669213082c0ac8177019200cc004804929e21e6c019878d0f32155c2ad83af08361f2e04f800b020d02ce0ac8009109257a4b0687ef2c5a05dc06480330d661aac398864519ee00fc35f85590a8a38cc383820b0dd2237c732804929e21e343cd87990166)))) (q (q (ReplayFast.packedGroup 6 0x7b44ae8987124e0b244ca82a900e626642e288fb17d2026c0ef8efa80e7005c0b3806f128e00fc4c8936b124e00f4a88862f132a0aa4325808b0aee16742f186c9250101be01f806f26d626fa037c03d007e01bca8889be80df24b43ed85e306b6237c2f1835b0fee059c00d807103da23fc45c806f00e60dc499e92e311ce1d1c36484df142501ce4ba862f12f101be045831f00de01b403880730cda192c1548673124a167450a8a132e0a1fb247fc5e323de1e0c99e87470d9225ea46fc017011600f401f89bf0aee18bc2e288df13951f6e2f1803d007e1864a8887da803b059c00d801d00e625a4a8644df807a00fc04585770b3a544431785e30d2e1b2462a8c7d103217144508979269e286200bc31f13ba022c01d803d23fe0d9416b816709be005c3b9894b12a624b200bc2d709be01c40b3801b03da022c01d803d23fe0d94bfa806d002e01cc2a0837f017a1dccaf284891372252c4d089cb11fe118c4ce8f0f02ee434a4cecf4b1fca09e47f8498b9efa09d486549538552272a36dc6150865178e4eb85e312a61dbcb8545e392a61b6c0b3807100e60dacbfa876f0ee21d542f1894b137e24b44e989cb0b5e0aa48bd48df82ce252c49682a911bd25ae0bb816b1d9d25a629f83c891bf059c4a589c51306258c1148d1c8fdb1fb446f4953863e27724a2c1df10251fb62d785a114311b1e202926926950c7e3fb89b50fee0c7c4a286c71396059c0368071059a19543ac803d12a624b415487ed1306258c1c194e925a6445a4a9c7f7063e25140b3806d00e20b3432a803d0c7e5bfc946826706ae260c111932512c51b1e4e9895311e222ac18f89450db61fdc32a89cb137e186c2d7867305521b1c4964953942e1fda4a8c6410865249601e803f2ea215dc30c95c691f3022c8ff431f91f20d5c18f48f98fee249432a894511f20d9c4c194e912c52496492831f863e23e44eb4925863e24944eb4945863e275a492c3570fee19541b58367124e08a4992892491f31dd4b8546c782ce01b4038836b059a5bfa18fc8f9063e1b1c36886cf0af227c218fc7f712c6499418f48f98fee26d447c831f12a225144b4897b2b8a32b24a2c8f9128a388c18f495191f2251418f8647247a25aa4a2c6c90da227d247cc8f900de01b40388073268e0d5c4a286d11351251618f8647244a258a47cc31f02ce23e44a88953128e32b446d91e1128923e618f88f913162574486c6d124c923e618f861d06ea26741ae890d063e191c368923d11f126761ba899c928b4ab44a24a17a566258a4dac37712c526c632c9592933b08a4ab5479986b6486218fc799063d247e36891948f33258c4e581670f32252a3fbc16712951e663fb92b311da1e0c6568799133a00fc2b986d1081618cc219868d0e8a51243ed83572dfd1e663cc891e8fef1fdc04586ef0da2059c01d803d1296260c1bb947123fe23b41ab97788fef0b4c1b986ef0da2551c4da47998676274a392d22124b91b963688629271249720b3c7250dca26c43cc933b045a0c7c0b389631396260c4eb92ad0fee285a392c9b106d61c9250bca1f007a49ac65683572b4e26724d8c31f02ce24b44b186ef143e26c44eb8a1713060b5cbc193c91369285e377924c936324b437287ed130626c41ac88fe93631b944b187ed13060b4c0b38373063e287c49694e90d4a191c32989b1142e272c47489a0943f1b4c36889bf0db6275a50bc1670c9a191c3728775143115e601e803f0c7215e2507c6230da20e6c86f497d8c8e19ca213c6d3084d250e0378071065d1b9637289d2923f247c4c146e5863e247c372493f88064e9a49dc0452701247e16b84de92134784be048df8b4e283a3f7c7ef086d22b624a95589153125430e955890eb3f7c777817120f9215630e874a82cf059c42a89dc90cb573c286485580de01b40388073135214fc2a087730ede26e44d889a11396275c424c61d15a521067f0973920fd20ce9ad910c8fdf101c24447ed86ce4d1a3f5cea71fb205b47e3416782ce274a3f2c3b724c1059e0b3831f0dcb260c189896286a31b942d392f2863f01bc036807100e626a20b3c31f06a25c943f2823706fa199c00d807100e61d940cd82a5054207c4aff86850d12059c2c9853f24691f963a187808f971bf4bcf4351863e199c1be823700da005c00e803f00e61f2c1a883550d82275c3b887550ea61f940b382a108a214e4244843108311f9603680710ee20da416747cb846e0c7c1be89d70f960da439247db8c4618ac49d47cb8cce01b40388771059e066c15047b78d92560218fc97d063e287a3ccc365268d1b6e36d970c8e4b08b431f96748dd31fdca244583809e012c30a860905490726065824903921f943ef882b0f364e7c00780a088e30e14031884329ae0ee21f4c3e9301d078e0ad82df2c290666144820f2715063692c944303d9046e04596a680bb01ec03f811101165a1a02dc1290fb5016636086ab03260bfa02bc0a30a59004602e8011019603046b08449031e373a008c7990dd2191408d805d0182112405f8007072a155c2ac8471031a00446ba85831b2a35746ef8de51b9a4c1c6ec8317096e3754680961d03320bc49a48a9e8023063402e80c1089202fc00881b12a0e3572008c18d0f3211c437486450236112402b805b00b202fc00381e30b06377c6e693071bb2) (q (ReplayFast.packedGroup 6 0x1ff43fc87df0f46230400680a89a5b08b4c084c23a7560bf24aec0451c2e0f649bf490986a6549436082df1a5917d62a5816d0be91fde5a8895d1692308c3fb88b712122d724aecb5112ba356c5a7495d8a5e14d45a68b5d09ca22323fbcb510fee2d345a5895d0a622d3a6adcb4b12bb2d443368b5712ba481c5a4495d8e0a1c362a0877e8e130344386870912ba4f8a695c6fb1a5517b62f785ed2f651b6694186d9165d355eb63841d2a1d353e60982a9168d2f662ab86d70d892f5e9e1874494331a4434d8a1897ab1d143af8761253e514a235c63b0531002e0fd8d4f0f4e02a4005800d08d52f160a396c897670c3408e49db86ea51c24eac21505f90d06169815106811d164ed874511e62df43ba89d493b723cca2d88b517451d16479945b13b623943af8761116a1a442f2874517b1276e4798b7d11ca2ecc5e28bd5256e1d7c3b086910bca1d144ed8bd697ab23cca2b4bc591e622d25d9c8f3116a23cc3b088f311ca17945d994510ebd2ece47992a917a9276e5e288e91765275645a8ba093a31cec32c86310c2d26f61fc848a936f151cbaa8670935f49b422c498185525b5a495c737287923de20483928f9f0c3c02d46978e26046a136cf3d1e0a15f47a2417f9386274449589d502fe1dd44e4417f8d2e26cc49589d504da26bc3e7835711fa269c0bf8d5a8f9f1bec47b876f13b64b4447888ed112e4a643e789bd11fa269ca1f814f02a234ac4c0492b84da26bc29989b3136e24ac4e449b793661dcc4ed86eb2792269a495cd57134d1a5e1368533135d09b634b89bd04da27543ba89c90ede1f3c9a989da8d2f26dc49589d50d2e1dbc4ed4697934e137434b8039006a01b2495c9b7006a24ac4d98d6313b64b44477885f1ac1358e3788535133e0edc4d386d1091e4844a1197229ac3269c368925e925726dc01a892b134e1b4492f885b10be4af44709393118d24ae47e835d06be2604387892a9aaf1b446ab93bb2f5d1f362e6941a8d2f55cc42d417f806600d40a886970f9a05fa6adc36713011f3e30d87ce884700cc01c84010c3e117c211489fa3ca227c9b64d59afd2335a409c377102509b601b803904d91f3e01b80390b3e15a219fc6a3067d1f363e7849110be5c8a34bc6970d2a00cc01a815102fe57dc3e64d5789225c8a6a5c12b061a284cb5e922e81d7032c0fd932701d5214637883b70c9e101424a88510881005e00b92ec81df005c0774d49802e4bfa4d2c0171349351600b982c9a83005cabd4d3d802e50ea44ec017113934e600b95269a5b005ca19459b802e166a695c0172e41349600b920e9a43005cbc34d1d802e5ef268dc0172e3d345e00b971a9a23005cb594d05802e47ca27bc01709ed1c9e00b87268f73005c3dc4d01802e576267cc0172b1133de00b95149997005ca394cc9802e50aa24dc0170935327600b93629933005c9b24c97802e4a3a62ac01725d52fde00b91dc97a7005c9204bbd802e477a592c017255d2b4e00b92969583005c9494ab3802e4a1a018c0170061020600b8080951b19544f8481383be204a544c24b25dd29fe0959431056929de0fd8207226528f612582471ded287e00b86bd05be0b7411894329027204c44f8e7694334ddc28645eb8bd617c48fe8744942f194c376875b23ea5b3250ac01707ee4b92509c12b022d017602e807b00fe044401681d50759016e076805a8c4b1894b9b49f5a78e2fda4f8c6ed19f1277636893728927022c24949d79932001a4e9c6bb02351d1e22f874690df1d049f6479187f221ba209c62b0f21041e0938106873b084c1ce406f882601ba4e5c08b27e915ae045856a85fb022c17e430381160c0a17fc08b05fd27163199574902f022c40b49bf811657ca4dcc7352de126d631998009353022cba546df8e6e5caa1fac6df07e9268602795429333022caa849958c3e5c724c8c2072655041e0728106930f0e2cb6d4165802e059496749838daa1d5a4bdd7c126a252a24bcc39b238925d6778910512d3107487d49638df613624aec137026a1c32475d33326e223aa4a9c1472caa254c37d84fe92a7051ca7a494b88ae114430b494786da0d1c180c08b0601250e4a18f3f07b23ce24a1c3d707c63cea496c0071a8210747294927886e10d41f880d9091120fe125817501d50ee600b96c0820700cc081400f8f5220fc055800f0771249601980c10f151c6e0a5850709fe1c6c25f82e491ff005c3dc868b0bb523ee05d866906f64e8246fc7150e420c92146c3f70519200e01a80331d39046e0a3811a8fef186c37384e52ad11fb637384e52aed1f6e32488ab10a6117c9e247478802192422045e383fa0c3c2bcc3272d7a047226fc27704ea4522259cf931f1209cc7d444ad88ca4ccc95e88852fd9093e31082250552093a18fc029005a05a20b3c6410466099a05cc03728d101ce47e92c880e304b408c406f847202e404b406d89661a54256403f9ee6430413a90cc807b18bc2e68298807705c4a6f401d8da24e24b47401b8bf6182c1354017802e059c4a589830076250c00d831f02ce00fc03689dd1296258c1698371007a0c7440189c50a82007201ec03f02ce252c01dc9630bc6006c01d803d05f60d5c96f933c80db0c7c4ee8773139500fe00b89828037005c045816700da006c01e803f00e201bc4a389912a2215e42bb936b0c5e) (ReplayFast.packedGroup 6 0x282a72cc129026e3eea418c73d1062048a004c0490011394e57982a916a1391e7e58d4b201538d61f3966c9b6709cc13b8f489a9703b46a54d8b8db22d72190c633064118ee31d86d723f514160a085049acb00e49d24bcb8afa0c3c4bb4b83829603540db4aab8e7a181c2ff873b0ef61df4394868e890b0f742424aa99dde05d483e4aa581162a5e17586c4949b011c0218f6e94931c443bf4a47948e454c100911c948f080c1039118948b2914523820903f644e2523ca45224e07fc8aa4a4583fa082c103912e948707fc10590c0946f432c0fe90e4946b06bc98e80a8945f03c4bdc47c584165cea1dfc4b7299e1f141df47dd84060c34a95880710121eec3ee9663022d224ea08803090ef1244ac8482f89222f5a09dc57f02f604ea400c70109b11fae5e5837717051abea1a95088bc705cc0ba8e9c8aff41dc3f5400b84ea002a2b4c087010a3d7a25dc12b0bc5119e90a935688433a247a581711ec50f1e29985268557139443b951e84fb09f45348771146a28fa13ec77514d1094651b8a69147e224c4778869100223c451783c70d7a1adc36086c32d4a0b9c0e28e5114620b6416886af0dde5ffc52182511a0e48fc0ec873100fe01ec0fb8a231156228444b86470e721adc35782270c4229942a8940b04fa1014be88a612f02296213eca6311fa136c377864714b65a4c533859f0afe600caaa85670ad236cc417846908ce1a5423881150975094651882d1112623bc4008a2f0dde5ffc479878511da47bc94c886911e222ac3fa87f30c8e0f1c17381c51ca20b6416d81d508a610842928a23044e362c48188fd14c62974530814f158212445e48a5b0a16094415582a9145a38d43348a5f24220ecc6b2845b2615094652d89030c42106c12886732992167413e8d0500de28b2210c6371156212c51186470c424c4c531842114b1290e7288a2f067629aa210c4652aaa19d42ce824b084213ca449ca2f1ca24ab451f43c7945e28dc5188a97149a0f1c4768b7c878f28dc54b8a4d03ae292430d86af146207145178a3b148e1af435b86c10d865a944498a450d221bac37685671496290c2ce83c70e62290426d84631b6d291644981d7152e292451b8a4d145e28c493c88f30f0a291254bce51038a28dc51781d705220b443778a971572154497388ed154a29ec2928a991ca62aaa552c8931c8e2a6254bca2f0dde39440eb92ad11e223b447988970f0a2994522ca37145e28ec14886bd0d6e1b0436196a505a215445228525152e2a947298a92952f186c0e28a971b66297254bc6c10d6e0b4435e86af0b3a167c39884db2fb62a5c554952d0b1a5a4a554c5511502394c5414a978aa22a5c5548e538da659c2522ca59038a391c52e4a3b8eb21dfa517ca3f145e1dbc5374a2f94d628bc7284a37946e28fa210c395084117b624885ed284928de3b88775146b3944a2f8a6a8caf18ac1128733080a195c51a88b110fa238c98b8695284128d634f86932b0d28c616b8a531ca628c429f87730a821dbc519ca5b14d2298c52f8a5d109229b2518ca3f14d628be1898a5c90a329045238a4d14862914525846310a123ae51a8a37145e28c451988eb1475394e51f837314dd394616b8a528fb305a43ec80309c7f12549ca951e90df2694437441f8c3e22ac425841f27a219c271dcbef117a2e921dcc14901ba0ee271ac4051c6314f452d4799844e1e62717d20d23c20b4c1b992629c53022cbc74e238cca2dea70fd419256522be39b8465080619d445c9299301222ba6a4c04b1a91385e306860508b1364e0468093054120e601a96448fcf011415180ab00021e2a3d0c7e71072364a086c3f902190eee1ea8385087a532c1dd88430f410a5e25b80e5052d382e0a584fe9c13022c9f74e078b1a084c6114e0589ba4824bdd4dfb8cd24c2a6f8c517034d370e3348dc295ab3f2483c81771da92b3e56a8ace9bdf07040f84bc18dde1bac3768bc09617069c05d854295cf11945854acf959e2b9a6f3c17102da3f6a06bc0d701012da626c853d16d1375e44285489b8702ec9cb4991826a26426dfc8f116f917d642592990f0a17d26dec6d3180136de9048b7c9b17089cbe14bcf947a2f3a6b8cd711dd2439c0be8fda9ae3362c0bc8d7096cf2e0c22f8b66950b119422e8a8a94eb2ac453a845f150936ce36985669b2f0ddc5164b0b88be2c2a126c24d17ff158457a4bcfa24209247924b8d8176570a56bc647127d2b3e567837715ad2b566cb8ad4970f00e401b80331de92d0e5a18bff179e0dc45c34b439b662d0c1bb8b8c9b670dd41b98b329b630544bdf4da98dde0c62036c39500d9369e13a931a9b4705445eb4d9fad525aac0b44d9980fe01ec27f4adf8ac20f84a4b4ad595be0dc456a4d9786ea0dcc566433fa3de4a640a891590a1a17dc19f4d919a0e0bf2188c08b05ae0d9c1884d8ba97a40022fac4030c3e11942fa850e9b130b640ec4d8784520dd419e4d858cd2480269ec4151a790bce17992ac9afb12f4045807b042e5a9c17f4d7b83b20bf26bbc2df02b60d3a6b8cfdb02f63aa2451cfd302f63a82426c17d1dc90796426841e802b15f42df88a310721f9c1dd801503c935be03e93f69ad7086410f83009acb151c2a580cf09ce138c9644d638c52555c9994d618c9a13f26adc4470a85230612494a48fbf0e2c1d6400d818a))) (q (ReplayFast.packedGroup 6 0x1db405193b70c1a1b042fe866d26ae178441d852d2c16041c12d8300820f049c00880070072181430782412c620a7464d8365258e577c69988390f6a041c698450385961cb436083012f36140a2f0cf77086d140e90a93570aae19b441d852d259e3eea235c04518ed114616c8300883300e40198f0c871b0fec2f0807b0a05070639e82cb08a21c7c38983250e5219b43b6876908d608b42a0819b071a510c152977129fa2684560839103810e3639e822d1b32066ca2182a504be1ec430b838d0a42106401781f088d71da4165871f0e2611446cc92150cda0b3423585410c82485439e976d116620c421948b38c821cf445386c5068e2a12235c5410e7a0b2c34b9215059611449ab872d032e1dbc394873d0ed211ac31d88b30cda20ec6cc82cd0eda136c2aa853910a115569d78ca30aa921462968eed03e621449ac8fbd1fca40f2418c3250a4243041c88e288bc737bc18044518ed20b2c2f1876f242a19b4228864110623dde7bb8528a07b2e545c98b9913ba2e927bbc40b0a6a5db42194831a07a10c2228c2cb0ede14b4228448584be4d02228c5e30e7a0b2c394872d0e261dbc3b692150cda20ec8eb8b870c76366426d811b26ae0c0436191dd04be095c16686171062121429c8fb908a112169d78f7688a3476c2288eb3090920c60a0883088a344844288451054912167f08ef121c6441483f90fb220204c40248484a3bb43042918fbaa3af0b2c31d921504b60964714851d072203d49ab8fbb9dda3acc8b74eed9f764412759d3551f9e05b475945e385961ca438f876f07e61cf423585e301e610243368eed1f7f14e42944eeda42a4464765c5412ed9178e39e82590712506c1d6446b87e65d5c1d4846b071209622bfcfdd02fa3bb209dc13b0afe178c7658fbe9f8725ac7e150f1adce3cac0bb90089b0305e40bd8eae9a6743c46c04d2fa69234d4c0f8d2f02d634ca8e8c21d01ad47160bd8edca32b3bc40ba907e9f7b3b240bb8fbca2ef59ac6f044df89be12ca8b8d5eb1c2d45be5328a6114be29b49ba8a58a2db046c89cc5fd0c1e44a289aca6114c629b49948a589fe73fcc0b99090a26705dc79e51319aba298c52d8a6d14ca1b3cb25412382465d9a894c2f704cd230653896b90cde2302893c20b224b04d49295121841e37ba88ec5fd2d01446e776817520f5330e19283452f712146336885099475c141e4802f03d921465388fff10a1322e6458cc31916117c6515117a21a3d140bd91aea1e328b45298371147d40be801816b21493f8e30094029e6f17ecbd64d5d9e6e35747f04f37ade605ec0bc8eb29abb4e347784ca7a1e23f8c0be8ef28b4f16bc2d38ca6871b4ebc1c641279e6e049a542c73d064a29d629c97b894e319b453a8a8508c629c2460d1171fc63bcc0b8908084c32304817425984b209822c7c1711dd90eee00393071aba376c6ec83bb1a690e3639e97050aaa0e342c751198c8210d288bd3552031442e0bb8e96a1cb439457d50fd8c361b2caa49576a1cb2b64a2f8ae0838307043624a0b94162bea86fcb2508b12cce59884651665432e826917d062e44c2860c6012e4d31c630e861b18e141f65f4859f17cd41de5a482a915d540fe01581f49ff70f841ed91be9f8f04bc09a8fc69f0704bc09a8ffa960b18743108b0481cf04bc0734f598092011c0218f829d5700d401c80331d5512b62568ae89cbb3d6481f4c7780923972093c1271f6604ac7eb4c6f98ee59bc637504fa9f25a32594c5af16513cd60fb81f314893c3679a8f0c9eb3033c7ac503f9eb2034c0658eec9d3f00d401b80331d3d40f61fb87eea06f60bcc0b8af49bd3001c1318d3b1c2a389c1268de8968f2d345a384ad16b1408e2318465180d3ee67dc8203041644927ffcfed230e418c18791449fdb3fb4827830b207d3fb6186831722693f961868317226d3f6604480aa956704045594c778b5e31da7ddd0d70cde44327aac0451ea93d2e0228fba9e93033c7a44ec59d8a3d2279bc12f1e953b160698ec49e6b3cdc3378f349efb3df41ee83e522dd3f4e101820b22353f1e7f6866f1ffd0e361c683c8815b24943d180ac9f770124023903c9eab011c0218f549f73447410291929ea701147a94f5d80863d727dac19709b13e5e3018235045a13ca7a9c0431ea53e3e01a96429eb7082c71a4bb38a8a3ac2521cf971f4a2ecc7ad4127826204bc0939028946f290c51b45a9825216a206bc04b01ad3e2605f8e93009602027bed17707c245b27bbd2350aa93dce2a0877c9ee303040668f8e9ebf085410d82fa9eb33d6406480d11e1d3d6677180cd21a53bd677a8f7101823b8a749ce931eb203340638e849eb33bb40608f769d27032406880c31d251e861ed87a0801345dc00491709e9704d40948fb49e93509c9f98f8e9e73085410d83009deb03240618e889da715c468347ef8fde122a723c5ff0c2210d26b1cd4f15d1282e1548b589283253c154892e926f04bc5054931926e24c44a08d631271024611c8091053d2d9e22f8c2096c33fec7238fb896bf19b45af8b6716c13b160628f769d3b3a745738ae89d3b19b41548d4f08be2d2273dc3d723a139966f7921d0605230676290371182408a731c12f035d39868ea854523ad397e1248af49cbb010c7ac4bff84922ffa72dc0c501963a12505c133024e40c2055c0ab0f46) (q (ReplayFast.packedGroup 6 0x479402584db0efa1dfc555875309f21f44493843102ca0b8c1c4872724891f464208a5914ba298c530975314b51d3e004874f06de210426d853f0a7a36223dec66d0f7714fc3be474f898e069a37fcc6513ea339a004c19b00111306336877e897f0364bb64009830a5abc299800888331bfc37d877e8013067400443ed87da0f2a004c4c50a7a19b400481af8e9e1c7c3c040098012049e3368fe080131ef4762870509f21ca427d8009009a130472380e123be020453881f71ce6477c8828f83035e1f54405962b0d8a28c4194918680131ca427c84c30f7a3b14093846b097e41240048f491fee013c91c960b193658f4aef9631259100263de84f90e52412427d84c3096a0c7cb80846b024e3b1407091df083229c477681af0fa21eec5218e73001205a40718d19064900260d787d701065aa451a81f7259200247fd90f0a09312fc723c2e31fee0594723970e9fef1d04a1b4fe18a7e1dfa3dec53d0f790d1e3a083471a8a1b123dec66d096a5db4bb980650e3e545c29f84c3033a3d2433697730902106ca7c87bd1eee3fda7a4c741068e351492247bd88361ef418f87130e521c7c1fb8f4926b23eec13b91ff1b153d268ff91fb2772164c5b28f488f7b3f847788f7b0f7a40ca7fbcf1320923e4c7fb81212622235a3dec7bd11ad47fe14d93bd272e49640dd8f4923eb00bc07947bd8f7a1f0498c87a92eee0aa43fd4d899b1247d2820c30d061641028fec2751dfd3bee13c8efaa3f707cc2598a2ca3eb298c6db8a6ea2670bdc08d856b0bfe184cbe54cd78cd25ec466b4fc78186033c7c94f839f8e3e0a658d1332021169e2d38cb0a04749e493e897ca03317ec301829c856f0ae415b80808f8b566c9ab8821017e3f3c3e28f4e9f9f408c51947c58086529c3d38a331e8a05c43e28f209e8b3fdc33790188f8b00d40b881310f8a3d122f0d1f50bc23f840b78fce8bc347d40bc85e0a3eb401c877816b215147ce09a812920a5094617d825105fd42f62c681f505b20bf2811d0950cde42f25b3d02316cd479e10a8d32a3cb1d3c38f877692d325a477851dda3ba44128efcf771f8619bc77691dda02a05dc7a051d782ee354a8e2caf317ca5d1c5cd5195aa7619d27a7cf4f1d2e05c47b64cb1996232aa7e1cfc322193dc60658f7090cb12444324ef581362baa72dce5b1de945de90a976ca2df3b947428eb903823b8281ec45f14b5163e2c78fcb207a41ea2c7c58f207a05b4757458f8b1e3f728b6c35906ba2bf28a5c727060544d657a8ae915d62bb457793b115e544c6ad884a2a25b033406980c71d1144861c584a2a23306fc0f6496b92d64d12885c40719ad247e6338c2118a2247c61950fb8d561b0435f8c989cb7033c72d50cf82fa3b627e8cfd102fa3b7a7f7c64104d13d262fd97fc9d8b3d24762411782560c9c40387bb2ce6045c0768fca9fab0c3c18b91508db745d436d80c51f59002e062800a96cf2d9c6074f09a012465487746db8db645d2771d0bd02da3d12759c16d1e8131deada81a6916714e429548419d66210226fd0b9202a05ac88244b389be12cc459916a960b51bc1b64a33a02a3d040b890b8928f10cc41d48c1a2c2229e63b90d68aab229c2aa8ea302f63fba453d0cf1dc605f47ea41078a82041a428c36d1ab91b6e835918f22963eb431cc12b038115560bb81791e110e3630186da85c74edc7864165886200a420682e2820f0e34b578165071a0b2c3b7871f0e5a1da43b281070cda4854bb68d992dc610c49db88a70ad62a141b686391a6505961c696af05961dbc1c681070e5a1ca43b487650eda2c1490a819b032e19b46cc82cf2eda140c39e84db26ae14b4460836d128e49c42aa88510a3e059471448c18a5a19b46ae8a328de7103404b438d85961dbc33692152eda1db4083873d071a1bcc5e28b750d2d1bce7df921526ae19b4bb6951928de0db409d8a32871b041c90a866d1b320b3c165876f0e521db439e88c1028e1a5c08882db0c1e1bcc1c648c18a5a4d5c336976d09b6230429c852d226a3acc77650f184ee46ea804d0091e5205b4854500982de47122f1d21d0bc53f0e80c81771e893dde7bb90d6994f43c4653496b9f8625ac0b68ea29e5742ac80481711e5540f60b581771db13eee8858f4e9eef3c4c0bb8ff69e1b17f4306842e9d9717f430684369a6734cc17f4d8994c6118c52d4893ab5635dc4494d339b120bea651d105235205ec7a04c7782f63c4a559c34506d926866a59160906f183c41b48b384f244b241dc5170a5516d62da8c3c90631cf41bf97608f6b1b0435f8ab28bc305cc83f45a98e4e0bfa281c06b00ce13fa0e0c30f001501ce4808072820f041c336876d0ed20b2c6cc872d0ede07042fe86c10c1e18349db954b13420bfc0a38a1508660e360a38557242a4d5ca6a852d22ee4b3c8b741c1a42a19b476582cb0e7a1a5c165876f1f7e485416593570ede041c3368d5d038244642038a3283830b2c083876f0e5248549ab82cb09b6070431d854122610706a0d9756820f19b40e08559020e1ca41c6410783824edc30685fd242a3664083814709fe0fdc21980a30d66090439e866d26ae14b4b2c916d05ee0044aff82cd1bc209bc6d58e0d1bee16a473e41078382028c9db860d0bfa041ca8b81970866140a083c1c10ab2156cb9e96131b320b2c39695ff242a) (ReplayFast.packedGroup 6 0x17fc21c9760999f371c661cde302da354a660cfbd2065322e5f5815118ad305e371923297973eec7bd433ba67e2f8c5cc833b18b12f1e7828feb02ee43225d7d00f216205c47994bab8e0251da5a2cb4516ff2dfc13982771d0d2dfe8fe8e8e968b29c40b88b1d963a09cc13b8f60963b3da413a908894e336cc7f482751e99283e3198615086d2706a588c38930b1a0c30b47bb87b60f848e0469187f60fdc34745878b0e435c0658ef08b0f033c0648f12898b051cbba432187ee161a161c00707c20f5473542c18b424cb207cc53301f21dd43b784c506ce03e6299852901f21564394872d1cfa38dc160804d009e01446d58e0d179639a2160c0f90a521eec3968e370e5215642ae84fb09f21c1400484b5058226940fa8e0d098e12ec6d542c19cfa38dc10586050bfa0db419082410d1e38944108de1026a50c4bef40f9aa6a14fc07c42bf941e2f8a07cc6910eea1a4407c84fb09f20d5c161836d05760b0215ec2bd057e0202160c25b058200f44ec8985129e4b544e0432185820db2161c3210d210b0616082c3010128661b98ba081f314fc07c4a0f97b64be45f3432189b60c824e2d4fb289103e6a9a80f8923f1c7c1a347bd8c565562372c6332ef9049e195808081f3049c3ba80f88c470dcc5c940f994e2049c1ab836d0f9a03e461e8bdf186a1b3c1b08b9481f314cc093836d0f9a0d5c29480f918ce298c6288be518be1b440a88623269a283c48f801d11c6303c32e83ff112e11d44e240f9824e0db431a8a7106ae136c3728729163a286432e868f08b61ef40d780f8943330ac60f8bdd2792054450c4b1d963a316c5f18b4505c62d3c22d865f0d1d2c7642a80f894e3049c26d8775064112ae5d392e311350c865f889e10df60d5c1b68c870f9a31cc9a688db241a0c8439f84991a7a2e9cacc933d16b90c8646d92bd11c2217c61f8c870da229bc2948c5d0922283ca3384ab183230b41ca832090ab4a6c94e87488faf47848fb46e580120d5c26d87290f7a124407c86d1289206bc37292e111c2236c068885f257a12bc255934b1cc60f7488a40f981f230ac32e88e918f219343759291182e11d4aca40f9aea62f24ac18c170dd6116c31980f918f11ef662d8be30da20d845cc46918a66131600484c51901049e2998691024e0d9c00484c48ebb33f444244c598722fac62b8a6917420dcc76241278a66002461c835700121a4409384c518fd049e63f853d024d1a460048c80898b512446d92bd23c2131493985eb178e4acc5bf45eb8da21244a2791e8898b315c368849123d24d2c3778bae824f30e434885eb024e12442628c268bd71a4436887bd17f63304a2486530bd61d72348c6911a1d1f261ba8b568f7b1a449c288ed17a91a462488ccf098b5614a2444c384ee1f22171d335289106be2a381af110a1a543488cfc835f2c742a3412797f60dcc5e34009824e06bc42a800909f213ec26287bd0cda155c2ac93232f361cb43aa959b0fae45c40d893370876130c3f482e28faf001c1ca85571ce2322c538982f0fa2577ca6a8dc48f7b001c1ca860d0bfa1d5421744c58cda06bc2ab80090ab213e49918855000e0e54bcd84c50f7a14b473e8e711aa25e4c98147bd800e0e5430685fd1dda10ba262c66d0ef90e2600383952c16379473a8d551b9215bc6d642e7861e2eaa171c007007238dc6f08e691cfa04d422487d6835f14f429f8e590f7a1cec42a80090cda0b9c12f825b035e566c262811b098e12d482482e2835f10d421881af0efe1ca41c483f301e50b9e29987bd0cda00247d58855098a396439d811b09f21ca436a924505ce49d43a987a52b36136c66190491b110b8e53882e2a0932d9c8ee50118cca5d826c4ca3114e246e2661c66d058e1cec1b7828f198621046c44ffba85e31a27c1d193025641ba3d2cf830869048609087a50ff53f4e3b6877c9f9f103405e4fab8bb65a8c96b85069f071024b894f49887a44027a2c283051e185a42ac66d00120fdc29e95c88953187425488549e7b03240618e8e801339640044eed8a6214a2308d0ad1e5e05c480545ff8bfe18442194c8f98ca4f1c647452f8a5e149a6c5c6d93042362a762c151105d235e46b800f0f8139ce29985289cb31d54294866d0a621df2723cc65278e30ca50fc6c1143d346e9fe90bc930318844c04d198c3a5302492c043124920de30288369a2f081c7e94ce7825e39624e8c55913a12e0e20497a693a71ad44e94aab8c96503a2dcc0350b71290e36591ea820703240814a358e7e346a4fac08b1a2d166e380859a924f1e9c05747d787b611c23e8c16d1aa10026004814d30621cb400447c58092010c7d54593819e03448ba40098012051c25f87d10b2658ac33687c50f011f462c98009028e12fc39d84c52c56046a3e2c6fb0fad164e336859300121f441fb81470a0e1bec3e287d7828e044407a91328fa30fdc39d81470a0e1bec08d87c5a76e3b2a2c9c53d090105965b38a32822f40442c990b4801314f40b28b8302ca062c0b293572d461c4c38280770fae19b43e8814b097e002426181170f8a3f3c5198f4f1e8a10f42c9c1711e79045e2c98a71237245d483591d5231e082418681168b275464a7f82a10b2647ea3ebc19102c91f461fb874f81ba122225fc72925850b8e80a87d320d505963a780090a6614fc29e866d097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a43d547e7825a2efa151c21504ba5e5491f82c9037a4d7a001c2a30fce1e2c3d38003294530462728a90977f04e481449cd939a43547bc90e1206218e48634a57826a04a482849c993923eba513c0d100b527267d685451ef5235e25b88d68d633b844e48ef28d531aa4358873086b7295c563835b144d2eee31e974896f3261caa04b738e3a1c44362475b97821d6a50fca1f1de12dc61ed91ca96d739848864ad79e3e3b1c1878f02939b273406780c31f21273686a80c51ef109b6019826d138527262be8eea930704e47ad4845825640c2236c46d09d213745bc446d96e213945b541c1a2f6464c8a68fb1038241ba229ccb908a62dca0e6c1cd05f9114e66d8bbb102633d215fc21122310ad68de91b90a8a43e2039c0730d5617f43ab877d057e01cc35585fd0eae0ad41588e4a856b0ad415f80730d5617f43ab8e4b08da343a15fc0730d5617f43ab82b50efa1dec6f095f92fc2150c23c847b024d0ad60398d01259d01ce03982bf056a114a30cc6ed0dde2efa229cc4318a231a461986ed2d7e260c3ba863d18c6303c3239290856b0ad415f807308a6391c3ba8c4317ca31a46318c5f1866123c37684271ff649e2213c6d30aa21ce447788c505a62e6a19bc49517ad0afe03982bf062206741cb42bf80e61864229833717c22f7c26e8427057d0cde19b84278c7a539a19bc453066e313c6398c5d183230fc26e92f8866f114c148808b25961c143ba8337188231146058c2f108a312219bcad7044e0cdc6088403274e191c63689cd1392109c61c4c1198ae33ec61843378dda1ce46068c091822304c26e86d30bda191c8d683372f7d2f4e32397be95af2bc456b8ae897875d1c5cb4ad795ae2be230cc61917e20a4457f808b25965e043ba8cdd06b229ba30cc61901165e024b4cbd3185e13a462546198522022c965877519ba18645f08aef06b2297a30cc77501161d5c30c85fb08a625a45ed8beb2f7623c4455955520fa1be43ed8bc292d31dd466e84530a6e44d41ac896899f711947024cdd8a6e120441e46a78d4e337427284dd19f5215e6258857185d2f4e27284dd187501ce039877c81570dcc51f407381560ad40394bbd8da2562a56fc23502a901ce03980ab18ce343c3bd91ad18d214dc7fd8c211886467473b81a311da417c3c184b7269a469462f92570ae501ce03982b50155049e196812682bb2b441af8b5a80e705743368a97235a43bc09b854523521a343439161235e033c10483e700e640240ce81970336467482f8fa304ee01149f8800126352a5e54b916d15c20d7c5f74a9794a6288c1ad8a6c924b0cb4195847e90b35cbc17e483da35a43bc2a291a888ff11fc23e8080904701f4b65415d8156057415ac16317790576120866d02ba46b4877877b026e151438291a90d1a1a1c8b091af019e0f9c10482b50ffa20f42df857b1c3205fca7891a48b27081456f42eb89ca2fb20c0cb3f2a7e2d6a0aec0ab02ba10442058521277e3c244b4415d815618d40ae93bf05d61cfcacc819d124905763bd8635015605749df818105d72f4c33e8f3683031cfcacc87050c6a09043368197033606740c086590cf619dc33e882323b205fca4985931cc21f1410482b50ffa0bac673961129e20f9c8e742eb839e0baa0c0c6350e7e48a41178d2503021a34ba44181ab3218d417584371aba098c1ca83a514da060453242eb9f8e2464a6a91f300f607b436c90671f5245ac8c581c12291057605585370ef618d40ae8bd310b217844b493be82bb02ac29b877b0e7e147c0ae8161277e25a40bd82eb0d1a3d0c50fc5451e810bae79b95990c6a185c11782eb1ab925a652e8a5914be285c52d42eb8c6a535403e807b00ea022c3e684832f2e07b448882630fb24d0c38882eb26cd249636c90f8914f08bc01848598cf619f442c86090cee208c29182f12a81216631a873f17a6244428e94eb0e221c7454b47ff8e7e499a3d6c1cf097902ae3be80ab1aa511b648485428563319c579835f14c502ae05591ad21de04dc2a291a90d1a1a1c2a1844d22c246bc21d8fa304120f9c79496bb0f4624920a9c0c31fb102ae05581530a86287c32e843b0cda229c8848f09033606740ad815f1de23decad590f9164a00c4b5d87ab0f5a1ffc42c846d01821a3486b824b04ee0ac2236c43b220a0f8c7498459078649b44b4846c914f287c453868d02f6328c2a28f42943f5b4450f48a78ef61c142a1866d24e6287c0bd81ab1e8606b42a28ca30d0e356c226911713621f144538f091d2e08241f3817f2636067413b8f32943f29645308a5f14de28b432a893e92131d041188635143e24240ce93e891934a6cac74153adfa150a055c8c917de354c4648d55235a43bc2a28543235210ec226877d0d1a356c7d18fc7234a316c09b80ab20be12dc62640ab832e42a40a881530155355662d8c4d277e5fac98a8315174923266a988c917c22f8c5f88bd117bd23266aa91ad21de151409b91a90a86356c226877b0efa10ec8d287c513623e8c382866d0d0e1a341ec817f018646bc8b0820926364bbc3c7949704ee1e9ca5388c89aab0d74537835d14c21dec3be835d14be0d741ad958f0d9e288c3e68a649aa7310c6288c6918ce2f446194d0f97ca5f6463345cf81b2173a4c2c67b1309270631a92b08bff270463e40bd81b210acbb580bc8873) (q (ReplayFast.packedGroup 6 0xd7cbdf8b1a8d4b191c2a9cc510f12319a19ec8ed0f06317c9ef8c66862b2f9463483151c8e1dd443f8c69067a0c54213c7751c8d0cf662186ff062a1b5421385251d2e0cf42928290884f109c57983590679109e21383151ff618fc051822d2706331437692770aa623c437c866518c6303c610861f0fb5154e6318c0f184231845b3951c884f391c6218315084e2d4437682cd1686149493b88ed23de1b5474b933d1735109e5a883830dda2d0c1668229084e0b1c4f8927711e223b429b87f323de12048b38ae706b25be4ae88ba8884f1bb45a182cd24ee23c44508c331736123c2138c5f283649542ce934f18c10d8639c8552862b2f943be836119fe347c67296bf179a0dcc16983151d8a1a943698d150f9a2c84a7486530a6e331a1b0cc6906ba1df40b386ff13760d84368893f176e338c3e6864d132126ee37f808b0c320d749a185c70df2076c3988ffb063a2e6c16989bb1b510d861b08b9a932353a4587493f8da21b3c67048cb8df21b5caaf48c59962440244ec44d034d21c632e85428e3f08dc6ee442b885626120b3c167059515beb7582b082cf059c3b98e6102cf059c53143fb8dea0b4c46243f3a20a3acc85c416798d20fec3ba83f30e820fec0b384670e3e140c90a8d9911962104b2c814710e213fc6a0889d02220f4c4d881e32afa3d2c784826d058a0bbcb7486970ade26446f048cb88ce14a429685150a2618cc4658713127d232e6cc9215178a232a49fcd2f0ad51c7ea5583f387e61dd41fd43f387f60fcc2a1852902ce119c389871f2dfa24fc0a38840927f379c0888ccf249224266f087d18fa237121f9c3fb0eea059c23383f3259e1cfc34b884087e714b428a8d99242a0fec0b384670e5a0fcc1b68909178a04ea484c6330ae634cc465c87108650fce1fd852d242a14dc0b384670f9a232c9db83f316ca48ac27f80290282585a465c52d0c6614546cc92150a6e10cc438867b2a2e34bc914922b0466585a1fdc3fb1212059c233877d1196366490a854329560b3c93989f1127e5ae24f8ce5318c524fe0b3877d11961cb43aa89ca92130fec43fcc630c8e31446218db117c90fee1fd853722ee1df42928bba87f714dc8bb816708ce0fec3be887f1197051c088836701ea1c4ca3d43fb8a6e1cfc6cc816708ce1df44848357119604ec5e28147022213fc01582db07f64df40ec872d05f9232e8bb80a3119524260b3877d12120cf248fc8410eaa04ea484c0a30a6e45dc39f846711971a5c43fcc6316ce163a2b7c7291b3225acb2c8bc5028e044434b8f7d2afa36d46e78d3b2c6238842b78d9a90a31adca9847eb86d251e2290cc51188624fc607433da38a318a166c64728b9059e5318c690a0614842a18167059a0cf43ba814f2dc60ac4465433d9a8a056c32e8635121248c41c88713123d0b360b387750a42053c1668eeb17c90b360ce81670a42066c0a792f715c621fc5f2416798d214842a196af1b3248540ce846702ce0b3419e82cf26b249cc3f58f76867b1df436a83692ad90b360b396af033a119c7fd935882cf14842a196af1b324854281819b033a119cb7185270c7a101c0b3886f1a8a0b3419e87550aaa35c43f5ce530fd50cf61b48f37254d059e2a18d99242a059c167814f18c630cc6288c4317ca2bcc323943f13e20d644408b4325c619a419e4167863e150c29384072dc618f436a873b1b32485405197d7059a1c4c192976102d2128c30581671c5209a2290d6af0a06053c233873f0a2e14dc0b185211a023a9c3ba88511dda31a2428d59910a13bb65f28eed06ba319a776cc4316a21bb46c34ea7a2ee5abc3be8bbb1cbe4772571c19b033a4bdca558b431d4e2b8a465cc511886319c57988cb0c5621f494f884b11ca4d3462f96fd0ae6303c1ca840328993bae6288c4318ce2bcc465929f23c521fe1988c5118862d0c43f4ec598ce3a9e1ae8be4867b053c150822327460cf274dcc2110f2303a74bc35706b255b45794d879b0e276a6f3c52710812b5656a8de71dd205ac7544e8786da0b640e783009b0f47c46c34e778df207c273ac40b1d350b7611d82dd038539ae538817716fd18e60628638896312c48ab4e63a14640040b88f229cc3041c6314e5f96ce318a72ccf3302ea42c26e4cf171ff205c484c4dc7a2522c1265fcb452de913a665a84e9197d36ce67389371fbd00560ff80149b5b2d9ca404c4b89da138c6254b75800e0e545ba4d8999f2148a637cc6f18da558c63e4aa5aa962a941314cf5806a00cc7534cb7996e139465a4c9f8d8260741814c8d993e118c67a4c11982232326adc07d00ea12226aad68d306e08743984c9f987213746244c8d991a13a464f4d538d561acc39844b18962447c72f8f229513081c54444d38196081c2694d0f87e24f4a67acc1b09ba307241fc08903cd134e12584d3107d182630480c501823b3a304cf6301963a0a300c6010c121a3a126d1bb22464664797824d2361337606580c51d1d32e609681331f6d26f606f868b1379325679b89109387180c305868e8d6300cc35889c29823139426e8c9497fb1cfc28a85371a26185a591c68d0ef9284e1868a12963f3b6c853824b21252c062e28d0495c70c5468f4add96462b741b98ae295cf2c045738b1e862b342467f8bfd179a054418a4aa189ba2a825dfcc11153520a612e91e68f57) (ReplayFast.packedGroup 6 0x3e6a7b8c3e707be468a787cf0f212205b48694ea39dfa3f9c0bb90c299cf1d04bb7493799ce24da000c035006600047548e7f03ce3a8a7b6ccbd19bd3a8675090709ecf282c63e4c619e5231848544f619b162eba7add0251eda425431c908a9a171b8c6854f57a2d63ea48c590670c724522793c53d091115e618685789e3b42c4779d0f902da3cca776d0bb1dd73d0c0b691089d2f0f8c1eb91ce9b673dec864903321c618e486b4937926e36cc0968fb29cbf3a5c72f91d307c2470a766cecd1d6205b47e64ecd82ee05ac76d4ea19d9a3a840b68fc09d9b05dc0b58ecc9b0333846c04e9787c63a5a3f3c1370fcd366e8768d9b214d394e1f18e529d8b40340b990ae9d675da47e784329d4f42b40ba8f2e9d372f74614945f172504c609881351fbd3a5e1ee83e5239139861ec83df237d397e1ef83e7238d36a66d4915e9ca70f7c8d04ce599ca43b2714c3831b1635c2710c4fb09f202026f3c5592021377602280431ead375e87390a302d640026d6d0a71e4e05c48024d81a05e43aa5d9cdad02f205ec5d94c25a332429482d80251a9646025b0ccdf1fe62d840b990ce959f09345e78ace8aff30946c0857e9b6b59ac6e94ce3a302416c8ae8ce31f3d21364268fd69b6300c424d83929b5b15146724da9a30641747d086392281366e0b68f269adf3c94852816d21d5353e80f8f670c72421a6a0cf9b20aa18e489d4d3b84ee3e0266fd0a5200605c47924c25a006337c6124d159a2a446c68fc16f02f63b6268acf25214a05b46124d098dde2f224fdc9fb15fd32c60518cb09a03084492c4cff9b16398a252c31f07960fac1828439094a2dd2672d00502ee3c9a117c22f0935338e31c913e99c333840b781791f95338683d81731fb9337e0bb8f2496db31949e38b6c998f450c8ce82791f4532f66d68e5e996f56aca574cb387d61222658c2310c7e3cdc7f18616994b56cc7c54c898e0e5572630c171200d310e8848f7b08db09dc2364bb1827a54c25d6cbad08ba2ec2612d1050eaa43aa60ac823120d16062ad855d259e160469247eb830a06443f5472f80ca1cba607c171202d3036b7b92508d4b058c3524b179822026c58b47d788c6152c443888525321f5a5e6cd6f120d1f9637887e4977b33f46eb4bb7a5d2519a5d4cba91912119465e4ba988c651b25c2c4631c091ee661d87b917bd2d9680b910902ee3d0a5a8c4dd196d2d0e23182aa8f6f4aec3db88cf0bd25e22357c4050d5d211e22e884725992d0622e951c964311746594b1b99062fbca2f8ba4961f4b449b68c249607188c5ee4ae7985a0edc63d481f903e321a571d66118ad2a365e18be08beb0ddc5cc45d191e223b42fa88f2874f1b5c2e883a69413053caf84a07892a1244617445f983e117c60649fb95b20ddc56849bb85522d2a4d2d0d7212a05b478949919ee244b478e49599ffa438c0bb8f20927f41cc0b7817b1d9d24366a78b02917f3c5c91190da915b21041a2935890ff0d7c456481f96b60ddc5d24487890e57323f8c6652e611f6e33282a08f73517c5ca46d390b65ca2350c35915e11a7e18f95668d3b0aa45a64619a6964a7c47995a88b9716bc87e45218a4230522b7c37317290dd611483750d390d8634983608aa7518c3dc41e983d2172cb694521a65e3022288c6ed0de231ea270c37317310d8634f86990d420d8428844278b6a320a19ec1d72cb50c56476878316810ac6531816782ce0ac43b78e468563319c0b384e106fe0ac40b383150ee631943648541084e0cf2270c1670a82059c18a84271d8a1384364833d98a24ddc19e44e18ee6319219ecc432a3e308218acc6318ce0cf40b3837f062a0ac69ed82b0862b18740b385410a720c5219ecc67084e059c7628541067a318a213c53902cd0cf630e8315988631444568c20840b198cb69416794c631a410284270a4208140b386330c320c5416b8741067a0ac42a989a5046e58542b684e08aa72d4432a8552867b18649ed870f06de0cf43af452182ce022c18a852106ce5e02290c31502c65bac16b97830c3215bc6338b5115e630cc31586551779059e10283150da6059c1b396d10a41059e18a82050da6059c16b852b0fb60ac42909615029e319c6218c51181e207c46d94548fb74f6cb75836506de0dec0a7818300e627ec5008a8d12b11b4e0b196eb084e0ac429b8c671886303c610930f28a913860a78c4318425634270452196a2195429046a5934a078c1bd92bf199a093a166c9a5046e0552102cc63062a081435283672da20b3436989f10efe310cb6882d70dda1f6c1a9834f2a4a182c686836f24f223c43fa8c51274e17a4811859d2da62d445798b9b117e31823edc14f2f7e3142369c315040a1a941b396d1059a5bac0a78c512f7e310a352c3672da20b5c04581632f025bac1a789f10c320dbc93c88f1115614dc74d4583880e21ba270cc51092a14441ff840510de3082127c417082a160c01842059886318c18a87db0dda0b5c323887f0a521a945038a0919be2c846728d090c424a4467e97bf274e32943f8885b116e053c2fb84050ade58545c282a9049e260433a968b040a116c1f2923b02e25b3c21884e100d91a9618a86ed0fb621fc32386a50ade053c36946a5862a1bb4352887f82c615bc63386470c3a2ef461947dba7b60dec6318c3318ce2d444868b9a8da7))) (q (ReplayFast.packedGroup 6 0x22fc6448eec800701d4045838f00060b5c1b384d7248a133cbe6877b199a51bc3b28531047a14a426c884080070e3c29f8002801b1d54045891f05de0bdcb5385db0491000e3bf811706da1d4c3aa838f00ea022c48f82ef05d20bdcb2c96e9248a133c0d3800d0d121a3437f838316d60a1c1058e930a0a22fc1f98eed000615147f3400dacb2069cb74877f0cda2694103826d0dfe0e0c13789a51cb60fcc77689c90a8a5c4485f800d055d000e23588bf07e63bb474b89c9000615147a4426dadd226941038e5b2cb2069c282846b0efe19b4045867b0d0e15d41c1826f2aca121c23e96e9134a081c72d96590a0a11ac1d8805d075a00bc0f88f5b04da07046d9816d1c6a3d0a1d8c3b11349121e4d2866d2f2e0ec64198b871dc61eec98d438f80ea0e3c1b397cd0ef61d942b58ff51fbe21021c7c075022e02661b6875502ce0b2c7fe407580ea053c045809906ce1d4c752853d0a66121a04cc0750a7e1dea03ac19b022e022c1c7875506ce1d4c752877f0cda21c41658d1705de0ba417b80f12cb25354362807d00ce04940ce816700ea0e7404c86890cfa5bdc2ba87b115665ee4137823507620a0429b8b870fb2397c7aa83cf0af62dac74989c91f721e4c3c588830f4616fc3fd8f990e0e3d0a1cecbbb295e5a2204cc19d0cda026432f92f5053608d41ce868e8133525415a89c9148e09dc0f3896915a202647a1407580ea059c0ce812500fa0b2c0458ea50efe19b433d868d0d0e310c3d897b90c2a14dc90b9001047e09bc4b48807237a30a48c84d1785960e3c3aa816712d22d92621c67b1f9e3fa42a14ab39fd25ee2403ce5b1566396c4038f8b22a5201e68b82b30646201c3d18f92956745ac7fc918a90e303fc28f88712f710e3e08b808b06da2acc3c0877b069219b432d87650ad60c9428f819702ce5b8c16584a307220e3c1c58fcb130a185c2358b6b1cbe0ad44e486851cb63f04a4a8209188609dc0d58949263530a6186906c8f7b30a42728c41183a31343de8aee9853320c6148c590f7a2bea806c3671f893e464b4816689b313647c896a69f0f1f0403844d789ae13442b54f858bb2120465e8c6f23a93c7629e8486949b09dc15a47dd808e010c5268f850a8a3e1a124c9a52dd23c7445f812b1a9641fc76e908304921f72340c6790d014026885854290a3022c4285007841607f41019112a00b38641e783ef138539861f18e60945f182c30986030a2e28ba800c08b23e93e4e78987fb1f253e2e5238f8b1e413fe628282b29fcb18543098ff90a453d3e309808b1fea1b12782c16d1e092d469ea8451047d0ace10382b326420c8a282c1351fc9131e2638504822f022c1b583650f025f343bd865b0c6a1cf43b28a85200254040c785390a7e150497b90050c2e48d4294836b0f0218d408b82f72cbe099a08bd50325ee059c3978117081a1024393846d04b656ec1804117aa06059c60a8a331e9e303c08b843d09d32d442745005aa06059c1b58257200614a42365003811654ca236cf4f175e5b942368c0f9e86303c85d5001a0020dac7df877aa0030dac3bd873d01161d943c0865b0c6a0d945428841023614fc0b38ffd92d23bb27fcc6b52d4d3fd6289852894eb03c439e865b0c6a29d207ec6bd01fa5ee27f5c1290fb93fa639f922c9fbf59640d34ebb9fbe0c341858ebb203a05b48134fdf9fbe0c3c77f90c502da422249fc93f2119236625a874101c60b7c08c84cf0f824b1c46c83d921653b96772979c9fcf0c3c8644fe5825604e48184fdfa05a3b040b690208b13162438145058d2214127eecb890a4d35e6b1a8d351ba605f46bc4fd98e821c7c34286169faf577c6f04fd1a02a05f47a04fcf888a26127e5c6770cfe339a770c27717953a963b28769150939ee33e84849cd704ec28b8d5c9ccf0f541ef8e66907f079c41f80851db538b68578f3102e2403270ec4111045380e319974894af0f941f18e7a908b1f9c52b884521c137767d4902a9b93396c6ee931a8b2f1a1c22385968b13270c2c4980a9b373c940b690a4801300240834aa99b362aa40bd816f1db5130e261919c9b433a946e44d69acd640da69dce1d1ad238b470186391b41224e449815f0061329669d8ca484e709dc1398e6a9147228c0be8ee09f8f06b40d597649a17342c99f4fc5a67e342c19d8e9b2f4a23b494c934b28ce2f7a7e0c37b1f7b08dc97a4fbb829e121e19d933f1d36342c2434fb7ab2e0d321bbc37716953ece14d8d8a9f573eac8659055061e44ea766c6ef2f9d21d676688749f4f41947d39189228e18e48b44f999f3244dc790918b010a5a427bec1711fe93bf67be96b49d1b3afc74686391df93ec67478eff1d8218e478c4ea59d4a05d40be8fc49d4b3a940b98ed09d6b3f440b981751d693eae865830d061640e27d4cfa902f605bc75b4fa99d7205d480d4f9180ce126a7b7cd8b26b13ca67f2904120a5130e8c291611f463ca410384c29cd739ac7b74833ae2220cc57a4f8b89863e622bcc7070af13d6e7ad90a09efb2ebcb728f4f040e20fc0f380851db931568c290a102ea3c8221ad519086a31541aa48bfa0663b240b69024909b22fcb70884c9dcb3e2c7be8ee489a724fc0b784d322dd3e2e0b7817b1da1213642690da9f03362c6a04f7d82ea41d269dc2731a7535068be8d4122ad3de689d915704ea) (q (ReplayFast.packedGroup 6 0x523c38f40ad80060674006851703360004045877b0d1a15fc3448ca707ca3d7c33e86310e7635c465b814f0dfe03f4bb097b906060bfc071948f2c725b7c0928bb303ce0764b77855f04de3c747a988030dfe1a24653868d1d261dec39d866d0a861c0c21d857b050202b445181ff27810a06381857b08760a042c8856d057e43941ac8bdb26f22f845f684e51ddd0afe672902b077e43a20f3c2bb1b1505767a3817d1d09000604580030ef61cec0ce800d0336145c65b815d00020b5c4e5924702b63f0447c815f057e085c0ec832f00ce00c40f384cf09362e0c29341e78c2a150c0f3856b04e71c0c2cb858883cf0e2c7ee4001801a145c0a78f1d03ce05740ce800d0336396c001855501161dec318873b0a2e32dc33685430cba1ec407e976106060bfc38182172dbe076449b914f0b86310c2238ca727aa11ac104826f04e64394000931b0496312c1ed8f3a84e71554104893719ea33941f38dc883cf000c2aa819d033635c437f89cb248e3f0415f827316d90576001819d1ae252acbc28d8a801b000c0458d5d085e03c439e865b001a14e422687650d0a5ee4b6896f72d4d00360458003085e1dc432d873d1aba0674460819b0a72150429f8167196e11343b2800d05ae49c42b5811b1a1a1234259815d0f7a46b2006c7711aba03c43368ea502d22a5c33f8083222e00347d1820903cd1136a558a74885f4b2c3bd40ad9d463dd477381ff01590ec62be89fe80a73d5472d87e71f52134c13689830e0e014a1a3c16f02f63b7a136cedf02f64202006d7f72339000e006818b000503be17c81d8800703bc3aa80030c1e17f4006818504da050c92881911b8d09b635986bf0d821ae4045813f8e5e063c64c40ef800600340c281911b5635446e28e5702e2363417781431c6e352c9288e24801b000c00687810eaa155c2ac85d918de39f2006c003001a03bc3aa81b881df000c136979b001a1834307813f01de065c0d08096827f06e402686c11a5e0d1c79c8301107604fc23f438f8a560a7629c877a84db0034001860f053a09b40d18b04853b000c00696e30371093e30285fd098d06e6b2c8fd6801b00343c08755000617f43068007072a00343bf85570ab206e421785411f0906e600383950c1a17f421b8541090100360068771049e0bbc001829d1fae06e41a3c007072a18342fe8433107634ba14ec003049e5f34177860f0d820a741aa96e31fad0a76001824f05da183c2fe97ca849f0034001860f0d821dc4be6824f2f360c0414e836506aa062441b8128853b000c360824f2f360c0400687711aea1a240dc8007072a18342fe84330a5a001c1ca93372c16045c00880390ab2156c484819b01e2357c3c587a30a8214fc29c83d102d239a47388d730106536a127c0030d6600343b897cd0c0a1afc30786c10bfa022c127868f053a0d541a382e780d601a499c429d86da092400383950c1a17f4219883b04d9093e00687711f7e093a136c60f0bfa099c17b8d2e849f000c00687712f9a001c1ca86b30c1a1afc30786c101161504124835502be056c1a3974d00d6485a124c36d0c1e17f413382f71fad026600383950c1a17f4553400d80060034177877b0eaa3f5a006c003001a5e6c302860f0d820c046ba877b0d1a1a24051875501321f440c4819d054a04a6b7b94d4813317f43068007072a10bc2ab8dd11b2a60bc4ba82e71b990036001877b0eaa00341778fd6801b000c3bd875506ce10fc302860f001a484c69482490c0a183c0d2870a801b000c3bd875506ce10fc33686050c1e056404c800d0c8a04a4124c29d0db2395a094c6c10ab215740f881f5243a01ec2c08b0b29aa0c0204cc0030ef6028c1b386050c1e15642ae81a5033a0e0c14f81f1280a191404c4117822e37440958d94822f04a409a8d9c801b004400380390c0a183c2ac855d2bd6584c161800d05423cd436c81f51c56386c6ea8d671c0204d46d3400d800e0e5430685fd089a10dc2e74003822e003400185330a7a14fc806877a80eb197c9cb40038006022c03a824904d901d603a826d000654042a0874f05f2045cb8a81672a0606440c781850f021da43aa824f2a320a84236426d80ea1dfa127ccbd146501d6001950305f2061408b807501b6494416281432e660db43aa8167016f25a460740758006022c05b807504931d94a99407580060be40c78191016e064c17b961b0ef60d9c03a865f05364e5c909858b200501d617c93fb0cda059ca818191031e062c0c282491eae1b643538074849307b40159520816f000c0b395030322063c0c28117016e1d943b8836d160a0b5ca308f4f08d902de001961b05f24fec3368191031e061477e40a58b1a11440f64075948e46f47d7883f22f1000e08b8003001b1cec9804003801a14fc00684b5022e000c03a808b0ef61dfc3aa8367123e0bbc17482f72dd249140d281a10a0a0924344868d270e401c37f82b516d622fc2bc8eec801b000c0258117014a1d943b6800d0eaa0db42b58cf90a510036052876d0eca045c001807510820bbc17b81a10a8202dc3b8800c816f2c146898248814b045c00180750ef61dfc3aa83670ea6247c17782e905ee5ba40b381a503420b2c12486890d1a19f49c3900716d602942a18b0b129602dc11f96f700560442052c1a503423aec29b80a51a260a140e1824f01c6) (ReplayFast.packedGroup 6 0x354c2ce80ef0aae028c88e81c5155a4cb455a45cf8c1e1b041a380571aa6155c2fe855d04d236421a3c057068d14d6344877c80af015c0a294d50a69166e6e5982f30362bd229ac53500ae0bc42ab82ef223a1cac3288de907be1cac30786c106a60bc407785570ab22a5c3ba8a6514ce288c534859f048e37e229ac53500ae0bc40778007072a155c395982f14c9162e78684e9abf613a229ac72b00ae0bc407780070aae14d4b06858b0ac229922c5cdf50a8a37ca02bc05701de001c1ca860d0bfa10dc2cb448781de165a02bc72b00ae028c3aa859a87bf001c2ab8d3f1bda2ffc72741b580d6019424140e79282273a02bd6e30b161cac02b81b501ce37820dac0ef0d1a121a073c58b0e56112407780071cf236346e283df094e06d448780e68b7f11246e780cb1a69162e2c580a30eaa1cac2cdc4d92c7d165e00385572c4d162e296841b0a52015c30786c10b160d4c0598a970b2e552a059c0071ba639246bf8db91a7e129c059458b8a5a14a402b858b0b2f14e4591458b81de155c2ac858906de1db426a843f124a246c48b86dd1245162630785fd263e2c1202bc0572bf6015c228c007072a3c3407784e880af11442bc8007072a18342fe963f303a10cc02b4581800e5994b3b8dc08afb29e469a45798eaa026229ac0ef14c513a600385572f222a4a26cc007072a17f42ae821709e51146c0c872b000e0e542fe855d09b258fc10b84f30146114226cc75508a31144294448b8892376c0698dce890f39e473e89d71b19119e7338006889b4cb453242839ba604dc724427384e65f8c1008dea84430a0c1108dde87bb01240218d6c8493001c1ee83df1cd903be233844d04921b042ab855d0e5a566c17e954b01dd119e12480f908ce1132228c5390ef9113612482bf08a2092415f8147089a0fdc07c84fe889b09242268451000e0e5430685fd0866092422685c12d5e2422228d6af03cd113600383950c1a17f46bc8fd71a5e10cc243442f8d82155c2ae845084930924217844d1aa6062c26c81930915136635986bf16d1122e124844d1aa6063c2ac855b2db2385c0b38007072a18342fe8433085e11f408f85431cf239c43b98c8c88fb1b042ab855d08a214b2226c249085e001c1ca860d0c1e1b042ab85fd0d560bc4a8380d501ba036cad0872b3032099c0c2819105de0d5441b8de908fa1dbc3ab95db089911f62968a971c95113600383950aae10fc56786d91d3a24b44864249885e113423e8d530492122a26bc79109a7086417e44c78d82155c2ae80a31b21122e07886c10aae157408882fd00fa341c0cf954a849311f46a9842f089a122c23e8d53089a10bc0788007072a18342fe8433090e00340888d4500fa57540cf87750491122ebf095d529a9121e3aa883a88fb10bc48c844c84db09b46ef444d889a24240f383478eaa354c294852d16ea2344bf083470219114605187551b21113621782ef03cd10be15f8185057e04fe35986bf0d821ae4355818b027d0afe15f8fd6868f14d43be42bf9af202746974283827204dc6e84273afc63842136cd4d02f639220f3d66b1b6a34d40ba8dae839319a46ac412980d60194245411984da42aa056cb33166d017600081970006596409d4053ac3e319201fc03f21b2260c866403f948a4c6c4c58983007d003601080670221000600180011e1200343b88fbe801b003400180010276022c3bd868d0d121cec68a80ad05ae5baca9283530fc20d3c1418aa92dee0f8c0d2924f2c723a4c7aa82fd0fce085438f80650222038c7c884b51a42133c7238545146e1ac496387c102323772006c0030002003416b834f0eda0034000800305ae0d3c1b7808b1e121d0409d87e115520d4c11b823d0c2a182c30195252dd624fc68681a51cb604a4293841b03ce12d42678bab09b21b84029814505e20cbc08881f7043e0174909845b170e038c04580032a4a1d0409d82d70fc20d4c11e84cf09b21b8425a82371a1a0d3c0d28f5506de2aa499f8e470ebe23cc3c2854b035607247d4816f11b107265c38f711f8e415c81a90612072072475f40539e12149c17e8273267e391c3af88ed11e64a643c2805284e710cc0ee868e80a71f9c7728f551cb624fc336845b0d0e152c1398053068e134ca1f89b3130509ce6a7816d1d19079e001854303ce2e243728ed3097904a6299812883cf18541398542825325a4723400d80060004784800d015a1dc429440ad801a02b429e8fc4815b000400182cb02ce25a4554400d8a720004001877b1e12149409d800d2c06044455486ff0a6614dc60884e91046117468a400d80060004045873f05b61f8455486ff0a6625a2000c00d00021dc4b714001800606740068001015a079c9ed95c102510a065ae8b4d169e4ea45aa41e781e2079c140863301e2145ca6a96e32dee1cec32f97b8850320ec318828083cf145c078863503ce14a2140c5171076079e39d867d2f7102b600089190006067405692470c16003428b8cb7000203c40cd8fc105ae34340af93db0e82022c17e81e70a86133c2cd82810c2a180c0ec82bf0ae2149c1dfc42d13850afe279859d1b624cfc4e389671c3e253a0f3c0030a2e4f6c65b81e7050301eca6a41e783b23f742b886e50a4d02b6006851700023eec51780f10cba526439d8631156500060ce800300023d7c05689cb248e)))) (q (q (ReplayFast.packedGroup 6 0x21c00c85570ab20be4a8085de8167183c2fe8269000e00e41ca85571bd209cc1ef83dd15ea4bbc024977e810f004400c86050bfa021c16596550a5214c43488776810f021c00c86050bfa02cc0ab8781044219b434784f108ce067caa585bf00ae001c01c855704e60d8c6f4844d07bd067e04396e303cd055e05980870022006430785570bfa156418e82f104ca37a41ef83dd15ea055c5158a29144a4e6c9ef41578c1e17f41328557000e0e54b718d68827f183c2fe8265000e0e542ab859a816700640ac808700221b042ab855d2f9a02cc6c880872a9502ce360860f069a122c12480190ab2155c2ec866d000e00e42a785fd05e25a5c13283ef152e16b46e98e151c820a0cb248ded1c860e146328a6318ce317c9e38be50402158c23793a50e9a4c6a043c0190c1e5f3404396e31609021e89c8011827e004404380a30aae06c40598d791bd20f7c1ee8a22810f1d54008c011030a021a08bc8210d1d02ce360819e8023004436082ff0166004413386050bfa053404f86912c7e136410b9838813f00643c04011adc602cc13382152bd60b0c00c8003000e00e435986050d7e1b0435c85fd0d560a34347824f0022045cb0987b51932020c190815708361e3498c809f1a6a1324698428d803255ba10ac0190c0a17f40a687810d22141a0d8c0a3036102ce059813f830a04fa059c2150d820bfc10a86c10166028c13384d9060502ce10a96e30c1e1b041a9852d083617f41348a970165099e10a86c1291a0bfa10ac7552dc6006400186c12f9a162402b830083631b042ab855d1a0e0c0a020c0190aae15646498040833f136417f41038436527a077d63905f902765ba8019000e0e542ab8559273a040c72785a71951015e0e2805680c32b141c440578032155c2ac8a6714da29941608a6a808300642ab855919d10066020872f0031010600c80571042010202bc0570082354c3c8807b120e006202bc019157a010602080192b36015c02080190e5a183c36085570bfa157417c82691af501060d880610082354a030c019000e0e5430685fd2a0e5684243405780320184410805680c3015c5ba85c100c1021e35986b9010d018600c8b750ab203e407786050c1a1afc30793572b360be406a80fb2bfe45c414f806111d5015e00c86b30d56015c06e809d2a0e1cc2066c60f0aae17f413397e515e9027600c805707720be43c8405780ae1acc355809d0e6256ec00c409d80ae067c00c807d24a1021e0c7818b21f5015e2fe80570c0a1a3c04e8007072a3c342fe86050d1e03bc043409d8eaa1df45ba88b280c3389470682751ae5015e0038395068e01063958b7508f90066077800700721b0402b8019013a018439480cd00d60134020804f00a201940338011022e135c16182fd303a090410a828d0d1a106cbb6925b087611c46a34215813a0184360801905fa607412080ef00ae1ca4066804f09ae01441618041009a012c1dd80070072004408b92c88207001c6f685611c9d033604e80610d82006417e8057019a051c10a8a15098e1ca407794d5000e0e54b05860d0bfa10dc6f08e7d1c6e39c46a88dc5026a082c20e89050205131e02b80cd00c2027400c84c689af135c10581ff1bf9135e71c81fd1c1d131e0a386c105fa0854c0e8a1501460262066c0610032594204ec007072a121c76584870032015c30786c1013a018417f96af06a60fdc0a384ff01de155c066876f0a4a299452e8a6114a628fc6de843e819b116c26d80ef0aae15642948531087e03349688a66813b006402b80ef0e0a181436085fd00c20bfc394868f120229a404e84c71186082c71344c7800e0e54b05848b0072326c892809c88a3001c01c8de1224a38da043d62b010d113697783dd848e092c69b43d58c9a54e21b1c007072a155c024977f1229006600c85590ab6015c07c973d01de001c01c8de11cd2112402483d50e5a1ca471b8e7d041604d496443479e1a121a0d8c0ef000e0e547868596810f001c2ab8a9915720e6c53d401980ae03e400383950c1a17f40438147022248546cc801908661702043c75500ae021c07c845b06ae136c0778557036210fc083877315622ae4563854711ba4d320d8c557019a15649688ab7155e2a7c56185470dda1b3c9e740cd91da23cc3c187850a8e5dea043c0610d82021c6ff8300813b38cc708866f1c71021e2fe8605010e1a3c02b80f901de02740838a68813b021c3aa85fd0c0a1a3c3be40878e52015a030c72d00af03bc003839500ae354c043809d0f2201842c5409d8d82134a030c06100ae354c04384c70139021e043806100ae354c0778007072a18342fe834729aa01ec3c8843309d1027600383950c1a17f44a3408780ae5944043806100ae354c00383950bfa0274afd87912fc20332043c0570d820bfc0308057013a354c36084511ad61e42030c0571aa6018404387912fc2001c1ca85fd019b01dc1fc87ee810f01840778007072a162a030c34700c2015c36084d71aa501861a380571aa6167407785cf0d12067c1f786450b4606c42be8007072a18342fe84330492088412080a3223a07141b18ddf1bb636bc6ec80cd083a59dc043838524b61e6c0308d57105a4cb426e8b212d850d8e120857d089216043cf8825223a0714b3c8557089a0d8a0d8c3dd03621fa2322c5cf00ae354c2d18057068e) (q (ReplayFast.packedGroup 6 0x1c73d4471800e3f6202ec00700b911be0038ce688cf001c5d84451800e56e2226c00717f911260038ade82ab001c0aa42a3800e0a8a21fc00716e510e600387ac885f001c4c2441d800e1ffa1f0c00713810f7e003843887bb001cad143bd800e5c6205ec00701790eee00388288773001c7a243b1800e3fda1d0c00709090e260039530870b001c4184259800e09621bac0072ec10d8e0038a848123001c0484347800e5ee2192c0071af90c86003869685eb001c46f42e7800e252a12ec00704b90b96003871a8587001c4e942c1800e254a08dc00702350afe00384bc855b001c915429f800e1ec214bc0072ee10a36003952c850b001c9144283800e566202ac00700a909ce00382f484db001c2b64267800e15aa132c0070509093e00383248493001cb534247800e5a92110c00705c9085600394f28427001ca974201800e54ca0fdc00729f907e6003924883df001c26741e9800e48c20f3c0070c2d072e00386c483730d745f641b197a2297a0cfc8cd0e11062632f881482d717d45a74105a836075c082415d91463a8a0acca6b14a6517c51f415787ce07e20a6d5ab112504fe0fd8201221d04c631a822d057644a4bc2411784120ab2081c6d114b903ae1ae8bea81d3001c16b95a3139503364dd8aec816b1a7457740b3800e1c6417a40a38426178a04fc6e324f502760ae8f74813329ac52e8a3f0626294a043c65506e9018e0b5881080c31a2c2a94059827204c202bc66503d1014e30f88ae808300cc0754039825a257200cd0192889005e3158798802b0f6414b401187b60052003c039000e004430285fd002e39f4acd81170072566c04f80390aae157405182f903b2010200bc0070072005c9ab40078032004400383951d9500660088039000e018473e80191aa2014c20e81931ce100660088e7d000e39e401c80191b1a015c25380591aa2107473880dd0d1a541cb028a9b1626000caa54061802200e400b80612cba3632030c0111aa200640038061083a05647384061802239e400384a71aa20064539817d0006392a029c01100724f9c6e28019000e0e542ab806102ea392c17782f72c0a5e4c65540398072019c03580190a0e021a020c011000e0e54bc980cc807300446f0844900820064003839505965a8ca0284b5013a00e404083f71e1a00640089405016a39f4738800700a6018c04c84ca8073001c00880b51cfa0f8401c85590aba04940a3814d0282363471b8dab01ca082c49d830f01d1014e0318019000e155c0298a7c80c700440318de0813b010405980190022501405a8e7d1bc20274031c2bf2d5e018a059c01100820064a0280b51cfa15642ab800707c20e546798ced2f26169400c89f7002237842248a9b01660afa05ac0192ff502762ab85592c1d0106003839500223b2c020406380221f42030c4cb003229f2020c09d00820182029c39b1575010600880190ab2155c04e80532bf639e427880070d661afc02084dd094e21841cd8d8d2f1a340a020c007002200642ac8557013a014cafd8de11cf213c47348385009204dc22483e1007201043468e250412018c421882b074202d425a94590b420ef205ac09d002200642ac855700a657ec73c84f119b21ebc27281b91535018600880190ab2155c02995fb1bc239e42788e69009204dc224800707c200e403080590b4e1a3425388611c4a36342c982091bee02ce1788450813b02740088e7c813b004400c8007072a02740ac8f0c813b00640ac8019002257ec64780071ce2026620e8d50810f02d400c82e700a2013c02680110ab239f47068e690f5e0ec2030c0190ab2155c2d38ca90b6e32ba02cc0190aae15646484057803215642ab85d90022001c73c8e7d1b1a129c020401180ae1cbc00840578022019c03580190a0e004402b801100ce0194034806b0032183c360800303ce3edc01f4057816a00641738051009a155c2ac89131242245c48d85a103dd00fe28b8d9e802f0064bf8401180ae004401f95bb002e016202bc011007e56ec00b8056807f01840088019002e1b0401f85bd05f9018600b8011007e015e04c80a3303a595a01fc03f002e004400c86c10d560bc4081403f8022005c01f80a3193d00fe00b8d7900ae58fa00bc7550022027c34685788023004401f81930bfa18140ab868f002200fc0a180870eaa028c00c8007072a183c2ab855d2bfa0be4a80818509e6005c8838de9013a0cbc0cf83dd036100fe043801102ae1d5405180190d82155c2ac8061039613c423385bf042a19b43b8843f027e0884059923f0fd200fc5118a6b14ce299437192d10c4e168440b403f844216fc0038039072a079c13681892936260c01f88351c9d04fe00380390aae0bc42d6813f1bd2230c1ef83dd144658ec579421581461d5400c85570aba1dfc10a81d90a8253e210ac0190aae156409f8de907be0f74637983314450186008808702ae1d540518019000e0e5430285570bfa157434782152caa5abcb2c807f09e637a40f388c300c1085605185fd0c0a1a3c00c860f0aae1564afe82152d6231bc7138de52c1a27c210ac5fd0c0a1a3c00c85570ab204fc6378e271c9e58346fc824715e5055e043842f002200640a293dc810f0044043819302ae006430285fd0d1e1e020d8c0190aae156457a85b716522c9a0cfc5590aba07d45968e3882af) (ReplayFast.packedGroup 6 0x416a012c005032206145e695010316009405990551cc646648ce81430222149c01685370a660f247058ba9232e12dc8cd40b39d4e32f429b80b6804b00940028191030a504c17c971501122f34a80818b031e022c0598a970e7604e42938537197a2d840a18111040200b4015955307520764524937c8273022c3ab95c31b1502ce01280050322061417c9715179a062c0598cbd0a6e149c854905f22c2352c62a40b396c23094a904025800a06440c2941305f25c540448bcd2a02062c0c781a90292541c05f975f027209346c58cbd04de570c14d82771c8a42947cf8f2522ba416c66f82e501661e5c0198111004a469c8d587a7005a0eac72982091c2509de0458a970e761d5c39587150a4e152c139851311163fcc7328247109657d451e8aed15d2131c575424da826022c13b82f1053a044401683a9016615dc65e824c853b1cec54b8e3c84ef32f4308413983225d7c0c29413000a0be4b8a8089031e14dc3be87150e7604e46c580b704e6398a09cc08b2b8659fa05bc5271cb1022600281850a7214fc2a081670e7a2f34a80808b0a4e382c04480958eca0802044cc0f191a28ca002c095032206140c7818b069a001403880890a721dc429f852b02ce540c09c9251028602da09cd5030ee214ac39e978501161d94100846c8113022431a813927b20be4bc2941327f6362c0f681d18aae15640ba908f20423da431c9088827356ec928814305f60bfc35e82db0cfa1dec12e829113ea149a044d78528260224928814319fd022617c97850c6a504c9ec93fb010b07b47c040718e5e0252002c0950e5e02540028149069a5d8a012c2f1022200b41fa4005812a0d340c881852826063c3368005152e00940a19251053a14ac2614025869a02540c2838f18c1001604a82f92a02154c1a6818b031e06140c88771078e059c012807124a2036c162965f0d121a340928d3305fe368475a937d0ab6082c9368085128600140b98ed91dae3a0c76d8eb7018e10f446b400592863abc74c8ead1d623aa473f80c7061a10f4002408582ea05f458b8fcc80e30f1c0b3808b069a1dc49658095032206140c5818f0cda01c4aed8c1480e30be4a098071010a05d40448e8f1d02352c7444089811204e42ac8f0b040e4fc413781b48273022419a81d117c22fb42728f10810b18240428ed51d063b6c75b8ecf02720c3413b82b2810b182401980851ed63d447b181391896011454440858066010c0428ea7211e408485783e302562a22042c08503a22c5c84941d184ee081c9f840719b42155c4c88143036e0744038909f162e3b42038c17500e23c1c3e082770f521e5a0e8cf6502ea3a2a038c33502ea3af478f80ed05d601c2012c0251e2e2c5c8c1402585f219b42ae81b724a203740e8914f004a34ca0e8d2510ee20be4a0981d10cee4e5c68d8f80804b044401285611e462c5c8cd4561840e25a441f8fa083a306dc06e925101161dc4318873b05f2484c32f81d11a661c0c10041d1811649d40e892a31f0115763b882f92a02504c0a18d3305f60bfc7318dad03a21adc16d8d8b0cbe156c2f19397054a3eac344868d1f2e3caca688cdf21be1c1c5d6455b8d6e18c492a9331277a56b4a63923513a10f1e045834d0ee20f1c96545599e163b0474786391dfd155e78c81752135154e04a96a1069b02540c7818503225404397834d0aa6155c09380dd0e5632522abc0950aa606440c2818f069a155c2ac82ff2e5e208464a4559832632522abc09503221dcc0c294130316063c1a697851b160be42a9863527b2063469d808b0aae0bfc38882008aaf02540c88773030a504c0c5818f069a5e146c582f90aa618d49ec818d1a761adc3618aa5012a0be42a98191030a063c0c5834d0c6a4f640c6877328265e147c08d8b0eea5bd45a281808aa7566cadd925102860bfc344972e869b0be41a6959b2b7649440a18d3305fe1734b97434da8261dd454b8773069a362c296919c869b0be432f92f5272e171c4d889c3088e30520dac58d1845025602e8775036a0254b6894ab069a14ac784819d0ee65fdc40f835f13f502560da805d0eea154c29580951e1205ec0ce8f330ee62a5c9df97850db1154e0da805d0eea14e454b93bf2f0a14b4784819d0db25fda04ac553036a01743ba852b1e1235746f1819d01e21dcc87c8169152e4efc04a82830db1154e02e877505ae3edcb6894ab04760d342958f091de206740cd819721f23dec8198d0d21920c5c13c8acd01362cc21a6c05d0eea058c2968f08836b01742a98f091aba06740cd81970ee60d342ac85370a66155c15884db107a06d4039455981e205a4726919d0ee6362c32f8d930d0a0a7a1a6c7730eea0b5c1a693e9046e56ac6868cc72686450c8ce905f062e2cf45668b3b166a1bac6b0455780ba1dd42968e6b1e125abc8d6455380ba1dd4296454fa9560a0c1c145218dda4a1424a92b4813f027c55186e71591141e11988a6801f031c21e800e836329bc53081b114b913fe1db8e3e89e3022cade41e98c6a07a2077d6f72f2a03ba1bbc377172913a632a801689c313845f144d9839e0bf226bd5b505fd133e37d849b04cd132e2908bda899304c41b644c78c4a2bd225eca5b14be204c5334007800e3f3a245c0070d0103f600380fc8003001c0004487800e3f92242c00710a110ae003842a88fb))) (q (ReplayFast.packedGroup 6 0x150a000c903004252ac034800100ca0b24011803f033a1df400f8367127d00fe01082d700460034094800100a2012cba281630a861df41b38fb70c16185422c4021804600040328069009a1df416780210eaa00fc00f83831b1645aa01fc02300021df402680210eaa019403482cf0e5e022c006812900ce0144027804b03920a6c2a1819d0a9e0c5c24397d30a450086000806500d20b3c481872f001a04a40338051009e0084025803f003e07242b18542807f240c033806500d201ac49f803f11810136011800100ce0194010806900d61cbc3be8291007e044418b402380ce01940db87650a72003403380650042008c025804d00d201acbb38d9f0946099a00fc00101cd0036397800d003e14fc0008065009e012c03494ab059e0c5c0ce829b01ce00040328069059e240c7bb84d50aa90c5e000890302761354420401f8a7e1cbc00089030042007c025804d0a7a14cc0b481a706de122418b8a1d14060cd44cb4489920627ac4c4833513c90c5e1b78021003e240c0b4800d0252000418b848902a215746c084d509bd12264cd898f12be34244c64317862e266c4c7882f13190c5e010801f120605a4006812900020c5c50289710aba33841794317862e30cc5068ecd12e50c5e010801f120605a400681290b02118c19a82d319c221944fc4129800204a4032806b1e4d04a618b800100ce01940358489025206dc033806500960134034806b034e14dc6cf4129862e140c000812909d61cec0108023072e0d9c292800d094603a43bf44eb8002019403584ea8a070004032806b09121504000877c862f0674397831700023f4a18bc58912050006397800080e3046c17f40018afa1d0c481806700ca0144027804b009a01a403585030a1215646cf8317252a23ec295819d00e252ac000853d0ab60d5c49889b1178212cc2b684fc862f019403380690a06240c03585591b3e14242c5857d0e860144027804d295600044d8800d2dc615d42b08bc7062e33022b1c1111cd515660288903009a00044d885030a12053c0b185330a6e158c47685588ac715f4481878328fe4f7c2b189930f9a24a22b1c78323de0d74aa294470e9115663ad92d10ca627a2284c58b13c1140e2c5857d12060144026974506de00044d88503143625dc45a88ed0f064f7c50887cd28fe24f2281c9030afa1d0c03380210a06142429581111081142648185030a9e15f43a1807106ae5d14284836d04ce1b842be858b13c23584497454f9206144c00688408a13162c2b596eb0705140e4818509001a156473585590a66102c39f8903009a140c2c5857d0e860ac40068051000226c4ba2804f0a9e0db443a8ea12e6613742b14559920600342be87430a522102284d29512065d142c5857d0e8615642848543001a39cc4f189f90bc20d5c42a45598b1627e44f7836f255223c4450864d0dd64a542be87430a6627b44f1896d113e251436e859d12aa27cca0d855906f62a5c27e458b8ee6240c0338065009a06dc000457d8afa27622c4c00d123d1606481895f12fe0cd44b8457d920601343ba872f000115e632391948aef1d742a3457592e225dc4b686eb279115b6326895a8ad708b415d865f26b9158e4b7895703be27fa2adc06500d21c7c2ad82c48ac327842b088ed25a24adc4f44561935a1e0c3689385284224e22aeca0108c6280a2adc04f0096197c152455993e6506c49a45578ca61aba2a9c6292df654da27bc649300d06e653581b91905136634281e6895b19b45718b47141619b405a82a9095a2b8a263cb8b06ba28fa249c02b092513160458727039507360138727024e0732261c35d2a9e5512117c64103ce08cc117446d81e20d1a21ec861154110a6103820b0ce5023e04782e6878f32f468a40e581ca16ea1ddc3e32a350eae023938e871f131407c8bc482d705ac62e434d844a0aa4555433582a2368c3a2869b0d464a7c8ac85f70bde4b72182c3730dde1d1494f91590bee17bc40e834085e30544af842eb800646b20c6c08b1a3a33241b7818c85cb03e4b9a42b3917656dc39842a38cd2199418241b5841e06d214ec2f10ae90a2e29f82b084ef075401e424d8a7a093413b853318a109de66293a314c61d84476929928ce3082126c53f18d1073e06180d10885009626e8024831b053c417414986ce5b4205bc1832dd502ce2488bbc8113000c0024085a08638bc2144025a53e1e1443695f10a92151c51392c4803300140c8818503160be45e68089004a0ac429e80192e2a021465e94132332457466f80b705e22f3c56e4085a826021200cc191030a504c01282b10a7a02240028bcd0032021665e8ffb1d4d0096044800503220614a098bcd0316063c0128019010a32f40a497ef1b1602ca0a4c72f049902165e6872f2a02022c042959b2b764944a7b81432d320bec17f81d70d7a1adc16d814905160eec4fa85271fa1052675382a51fda19945ce9323173e1cc42db8eb4810b0be4a0982631d4e073c0c68fb2803302240028191030a504c5e682f90316063c0a482770032098c1788f6c8033021411680192b861f6c9ec81f084ef2f3492881431ed905260448191030a1cbc0c5818f000a0524126d5bb24a253dc06d81430cd20bec17f81d70d7a13dc151414985f2504cbf7808504c60bc467f4085810a04e616c84d8816f4604852915d1a96) (q (ReplayFast.packedGroup 6 0x5574232c705000510d678290c8885342fc0b68ef8884b3b240b69032880736646a443e98d6a09221ebcec902ea417a1dfc18f10810e6e34692d8869b3b247898edd1e66352c790400f87ae003a10cc03f2e7d0186030834d137a0a34ae5401794962944510864d002d078610c85710e2e534a0bbc533056103060608033025e05dc43981e086f705d40b78ee886d30e6c0b781791f910cce1c686f2848b067415a422b856e08b47f741e583ca106c29681e514da079452d903d083619b42408a5d0e661004324861f0cda279c6568e6f11c6212c45588b1132a10943388675048a0e542ce878114ca18ec51141e594b640f40f2822b14ca298c2008649083e222c9b78a5c810f021c260422baa9a29720f2ca6b010f298c52d84010c9240f40438a650ede29bc20f837a810f1dbc1f48a5b0802192481e8a6f06d2294c0f28227045208ac04383bf066636fa0f2c7350c3e0792043ca6f0802187c5298087044e08ac1bd83bf8802187c42588ab084a55542d984f686d31cd42a884010c92187c1bd884b1156502c1df842509ee0da41228a22877f0efc511864910a622ac2ae827114590efe30f83bf147e1bbc952857911e20914425920487d31d44531841b0cda120431b8a650bf6296c81e8a5d113225e42ce859f07d25cc453343bf93720dee47892a5147d02ae0558a5283cb079452e420f858e5c54107910686ef00b41e8434b8e2a09ca0c6c2d703190b262508030829b35dc0a64101820200c213dc2bb045a5ea2121c7370d8d0816acf81b681df549416b96eb01dd014e0298c39040a0d9cb68837701160d9c31887570486149c1028c310e8a4a7c164808b06ce18c43ab815b0eea5b449ed92472b5626fc2c085c304f50b26121814f1862022c1b386310eae5734293873b069609b460d42439862081404583670c621d5c3ba96d105ae504c1a9836f04860b24293827b81162d2c5ea88f11142088c61d8b95186e387c0ef959d0b3a305c61a82a7077e5eaa121cc330eea2ee4503896914ba2ef4109c1a900b908161028771187d081661c805380a60da43368c310a9e1dfc9ed96eb0e1e0dbc0a789a9038a081461f861b17ae0cdc44a848d0d2a224413385670df61be42cf8cd4840b084c67740539862014c619876f1876150429f8c1b168630ba053c87d11e24a242864053986213041028c3f06ce30cc16b8053029e2f4c053836f2b820dda053c73b17ae12345ec86fb185d014e323836705ae022c21a834f06a60dbc111860b0c2a08dc5be80cd11e2014c3fa88ab181203343238aed169630bc310849d04f626046788675014e076c2ce8c1b08b65b54a428458840b081461a421385ae0d9c0458bd319a61bec1338069091a0dbc5eb4205840a30c42af866d15da30fc10988ab0ede30ecbac89812e9e1fda109c87d2911081610288f1085108166198c310486084c576859f186e1be42ce86470c36157c2a8873b1156100c604863d06f62d2c11286df1836081491f849686f708dc0f1837b0cca4bf401f81e6880722ac425861b0aa21194201892b300a09142124429a54a2e52109c61b085222dc8f092c116fa5eec370836f0425125e39d836705ae0afa109c213185d10a632395550ce65304604863d15da306c154840710de2d2a121c647187654242d788f111565554604863d0836186c2a886470e6a542436585af111a25ec47888ed19d613bc2768395112e22ac94c84290ace19c44be845b08d2090c1ff8432848722c42858243092e24cc6b2458182be07244df43d588c60f522bed46b0e8915d63b88bea8adb1b2427293b48ad714fc5f040b38d961b8c24880b325f233f40cf85768a9b0c54bdd43078d9a1bbc39a85ed060e21da21ece47087a2efa047c08f02150e6e83c81731fb501ae1cd850700d50e6e331854c809b0134beb41e58aa20e6c0f285f88ac74d2c2b0d64709ed1576455861f0cea0a9ca22455b89221b8c43086190d9a33f45de8577133e268c0cf45598c161dac923429986fa039a0eac5d303aa0a622a7c37f27b5148e1f183e723990ce616983388a1f00fc0fd45098d921eda262c13728b1000600084c4839b00040e6422f800208ba0c6c0010319141e0008506899f0004267414d800205321cec0010739140e0008e2080c3000403044eb80022c0226fc0011b11128e0008924824f00040934073800201ca23fc00108fd0af600082bc856f000415b449b80025a22244c0010b51121e000914a886b00046954391800228521a6c00111fd0c5e0008d3c859f000469242c980023482109c0011a3907760008a3483930004682412980021c9a073c00119f102060008cf680d700046654069800250e2033c001093501960008c9c80a3000464b404f80022fda026c0011649012e0008ad2807f00045604031800200c2011c0010101008600087730eda00849ed877105ae0be40c2818f1a72504c1aa80030c2a44647df8a2d2b3e0b142594021800218cc3b6876504ce33e429f877105ae022c32d873d0a8214a4011803f1a720d5411e80210716128c10981a70f8e10d201fc46f049e0e42011c0010c661db43b2826719f214fc9ed87710ee60b5c32d873d2eb656ac1a792471aee266414f89bf004244c40ee8d04804314a4507401fabe2143c2018c0a801b18841a64001801a013c011802105ae1cbc00088fb2f06) (ReplayFast.packedGroup 6 0x2d5c5ac86ed169223a45a6405b8cee19fc0f3404b8232051402d804b00ba116c16b8e47087a151c4438885253247840e6814f02c6060c00f8a60839b0d3c1b7933f1a161d7a0c1c15b0232085c0a2805b00e61a1c3a080770855051616b80dd0326541c17f41198eca1d0404582d703960084687837f27b6491ca0995ab064a26a4301868709e5037e0ec84f080b714fc16b8fb700b635dca09804b0ef614cc04586030eae1a1c2938077847608c42c0405b85ae14cc04582370462180c025866d00b60bf418381910ef61d5c02986871c8e149c20d86e500ba4cfc530855b14d5016e025975f0116012c02d8603065e0b5c9c8831d06de0194380805d267e2994533948b14d5016e02582d701161a1c341805b028a0c0c03b8fb700f608c411d84f310461dec216875680ef022c341804b0ef601dc3ab40d9847a00c203bc4750a5d016e03d82d705fa016c29e882280b71a0c3a086870d1a022c03b87570512016a03bc77b0097085c045804b065a1dcc03b86872e6901de10b804b065a272c0a1877500ee11d421a407780960cb44e582d705fa085ca55807b00ee17340ec95ab033a549203bc14300f61d04341882300e6016e215842d047613ca025c7750e0a085c16b808b00b601fc0fb821b065609dc2eb820d13960bf4b9a934303a61dccada804b047a08dc03b86e5079e1f1c7ac8193108a01cc72d842d29aa0d3c1b7817f01b2037c554893f1dca0ca44c1880d0232262c963816f1ee1037e2018a3e81b32d4c5688b5d16b62d54313948280ef016c19589cb042e022c2eb97350ee601fc03b8775090614dc06f404b8bae085c195877301165cd44e5807f00ee07343ba82d70e82491c1a9842f030603c401f804b01b1016e045805b0df60baa06fc52b032601ca06cc52b00e5016e23f82d700b6008c1f884790ae60b040408fb7295608ec10f8d7a80b71dd438282170cda0b5c045874100f202fc06e80d908f6037c16080810396087c37086f70df2272c17e83cf2b6a4874b688fb7295600140b1846b108a08ec1a781d906de157c2b985cd072a3cd41fb824b02fe109c02d84af07b63c52257c46b095e3a447618f010c723c6a02dcad71dde2c7c02d8ec6895f12dc1ec97f31d71092e79a824b084f2b4456c8aff15d6204c57b424b8066211423584af0496109c1ed915521b2425c3e7912e895f11ac6d484c1095e456a260c4b707b240ac892904c895f3e7489e917f0c7241621edd49707ce0f6c8b94427a096109c82343f798160fdc3168c4f189a50b461743f787ee2c52213c3e7292d0fde5848b0d0aa62c62160c7730a85087e16b874107b9084610f84d2841b084410682fc842f0fdc16b874105820bfc18182171149086e10d89d48677051c039430781be55c2055c0ab14dd0bae16b80651f6d02ce685933f0f7202cc19d93c905d62c6a059c7b9267e05640598427098a12c4299885685d702cc0ac42d5892233f4466885b0d9a2184189887725e6011c257820b05aa548a059c7b9267e342c33682eb06761244183830502a225944b08ba30aae1434430887b016647b45ce430789222fb45c586cd060e218467e882f0da615f2175c08b05d60d5c26042eb8f724cfc2998857059625a417585250996285c262c5371d351306bc08004897b187420286491a32118c27b951f088611042a3854b041203141ed84c489631b449eb86ed26da12c4476925f0f0605e4a2444b190b6217c8f088e1279906f60de84f2894f3aa42538f2c8123022c39886f90bc5015611c809100aa0a8224ec6410f49121658e908e88cb1be490e400b908a27346d4817b15ae3c447638e9500163c0a21ac52d00e507960f28a58885318cc2194425808a3d72201ca6f097a28b2073c0e704cd03b61ab978101d90fee22d8762810b0dcc16986ef01090f5e376849519fa236c3a585e50bd24e9a1dfc4dd0dda484429088670bde5e221ced0f7205a12dc879439387720b1a1c7cbeb143232021b0c68507710d6e5a2896a86170c2c7708f76869b127c1c9408f8c82023a193c73907f5073601781cc864702d462440e98e8203a2179c37305e50c3e68f8d9a861b0da46eb430b915a357205ec475017903b6076835a853f1ab41f4406f853e01ba117c6bb045d0a263a08cb0840717cc1b041b58586099a0d9c3d90a45068635e8484830f04cc0b99682826b098c258412d8c7a0e72023c7370bd9010602380408257436c815830f218500568da91bd20ce403c8d984a700290476794843481db03b41ae8359165503b6572835f1805032609480010872019a04dc1a501da063c83f83bf1e120bbc850813505ee420c1018edd019242c40958323101a202c3ea81b30342409408e94e51fd612d4271809b21762e440a3838f080610c2095c30d0342409208ec31d025604743e1880f245e0c8cb349095025a06d4845412d84060bdc84140ed834a06840c383bf031e10940768ef306163bac096828905de5ba41868a130f86203c232832685130a2417796e88617061c0c783bf1986046c38980028513080c17b8428830f3c240c383d706160d340dac28903690f5e78480d52a0d0d3662a83d7069a05d44d0919c886b10d48a4430b831e0c2a21acf2920ce0c3c8c5430b877e3c2421a82ef2dd212741858ef2893b0efc78482f708520bbcb748203093a0684212449d81da))))) (q (q (q (ReplayFast.packedGroup 6 0xdac0459735021a05dc0438e231b16466406f8251024f402c0be8f2e821b0a44077c0b30a4d006e14880b30a4e052437d836b011605dc0778e230036021c39884f909f608aa043c7750e765ed4ae9810d036e08542bf8250803705240778b7b0c86388c137873b06d61bec0d581770836021c3ba876f0c7e02cc396872b065a09ccadb822b07a6540406083f107d6511400d8eab054e09941dc82471eb2019c041810b024209fc055840528ce329c43e92bd10a622ac44284d10886152c49b81cf071e02a427b87a70c361e3c2d58c6a82433d64137836b096a09046b881210fa6049c0cb903a82433d340908ea8824f09bc25a87d302f204bc0938f3d09a240b2097c12f026643da0bcc4d120d1049e75581ff0f1620e47c787a1094e3cea060c36b065a08aca8083d31c461cec37d81ab2b6e09cc395841b0ede18fc2bf9445015609941dc91bb21ea402c8a28fa501823cba077c73b06d61bec0d581770eea1dbc045863f048202cc6c5838301be03bc09381f50cd60dd41178179048e06b48cc91b7201645148569123030e1f8ca4341ad86d653bc13141798eea0dac045973504a25ed4086861081df1dd438284b50e5a13e412882fb02f2163407741ab85b210e2093c0df0df605dc3ba836b0c7e06ac395832b03da165417083c127c2049cad28f3683571c1404584b52e6a09449d685c901de05e63a78d7081df46648059187228a05e425d90f50316418a06fc6fb0eea1c141b5808b096a18fc39d83212cb208541398d5b28c65cd48c3906327b24eb425d9144810f1dd43b780ef010e1dbc06f40ef8ede02cc07741498df61dd43b780b3197a05242318bdd01df03bc0bbc77506d61cecbea810524165a6410a41498ede1dd40598149180a05dc5f941498eea0524534417797f22fec5e486ef171d05263ba876f19021dd40598c570eea0c145d040ef81de037e06f8c2c81df2a0c5478a81148236f454340df8c4602cc19a8c1e8167077405980df011614cc0778c0b0c7a1494bc082911c120d5c5468aee81df05dc059853701be14cc60e846303ba191c30f8401185e2e5c95288f11096107c2668c448167037c05985331891037e05980ef01be29a2076c4dd0a91037e0ee814901be08440d681ab016603bc36a80ed0ca62be45f594e9174108460d6814901de02cc0bb81dd26da23c44258af9259a304a0d6c14901de02cc0bb81dd0522149461c8a17182506ae07780b314d2058c06f86d5016614dc1b39781003212041e3414981de02cc29b8c2681df037c36a81492f0203bc0ee81770a6e0d9c5ee8b8517bd052625a81dd0a6e084c0bb846301de077437692c111e61e1447888ab10a6212c32387350a6e07940a4840124064b3467d8747084621e4aaa841f035a06ac02483b5022e09c4a058c34829302cc5ed835306ce0524b7582c71ac6006449f40ef83ba05dc37692c111da47bc478884b0a6e03bc10881e52ba2120c9668b908907077437692c111da47bc108853701de0794ae88b92842303bc25a81dd0a6e0844109c483180d084605980ef0a6e32f40f281dd02ee1bb496088f30f0a23c4455884b1c0a5f6c2a58c09134e26ac27384e3035a187c43c95552fce481408b817b1b0d03be10880ef0a4a14dc1488aea842303bc06f86d52f020d5c0ee85372fba2e4a077c52501de05dc0ee8291170a2bb2077c17701be1b54bc0835703ba5f745c28b94810f021c52c40df816628ec0ee40b38eea037c198817703ba1d6405940df81be294c0ee80df0eea2fb429b8bdd0ca605dc5ef82132a79037e31886a502c607743ac808b1c120d9c16b96eb0eea1494a92804b010214cc7db8d0d04ce1c0c305941f01de037c108921283bb07741458c6903bb077429c8a6e88070daca8094f7056e56ec0a1825083bb100c2998539189e022cbc083570816149431e8c3f03ba1dd400141dd89ba38245f8829115fe089c29b8c2d1902118c31085471116222444388ab10d247bc27b87e50ef231ec3328ba71a460772201c539183214dc61f8da5190214cc30f8403185a117462793b109ba31cc25e8aff283616744db44bd89ba211a257c519062d12165738c4e842f34542a28216871315141ce437187ba0bfa0a0c14107110c6e0598e468633022c96587570eea18f424040d9999a03641aa427f89c231720e6c1cd090903161b882d304521e1c402827f24de0c6418d80c5040e29fa241cc21183633ec60e447b96c628b223cc54114b510d6b84956503d63442201c6490c8e30b21fcc36b04a10fde37884fe87b74d2c25e437b8a9e1dfa1a9c16317b50cde1fc80dd00450cbe7d88f0a863b32947bc43078cce49c20e1c2ed27fa070a181c76504910b8637c859885a3022c17081ca85131df44d8877a80e31c4c396807084f32b8c3bc8337064508664df8527074a0862023c6cd0dc6011c248887705a233f418e82ff10b65c5a043c087151509deaf8916310f507162d786cb25e6290c2e588cf05a2071442e97170605092eb8387ec84872f2434c8242843f0bfc07e891e82df466c87b816f215d085e83c837b2ca508363e4833482af0d6419f40cb841200cc06581570ff5073658e908504f23d8a0d0d157211e05d4785418383062c7413a8b7f02ea3e6a0c1d089227605d477f41458342135a037c66900dd04665ae92a916aa2df4a2d875f256e) (q (ReplayFast.packedGroup 6 0x1049a5929f11e656a4537853f14be0036531804d14de011c535877514d25eec476929911e61bb40598a61001a29741df8bc91c0a009446383b314b6116c6cb83ff1bf5011e0268a6f0dda02cc5308a6309ca297402382d506ce294a026c0b314c21dc43b78a6b14c612d4272808708f1008e00d9694801b02cc530800d004619b413e804d00c6294c1b38a09069d018e011804d2666296403183310eea0562031c77300420262026d29f0e8a1dc45374023801a018c534804d03ca2964999929f0e8a008a031c01b1446089c1128a531ca2223c516404d94d2125400684b5147e1bd4026929f0f0a218c43686f50c7a12545318a5d2be2142ca8f84dd242214040a783ff14b615242a383b3022606a422d8469034e37ec03180b100da3aca026c63d01161cdc531881b11aa1d145378107009a0d5c3b78a5d14d610f40e2920725e60c4c1a88a6514b616745298a670b060c22026c33914a60d9c3b7843d2335003652e8a63008200343a2929f2666296443686ed24224d2c46383b314b60ffc0268a6908ea0694c05404d94c6003437680410e8a4a7c46385ef24ee23c43fa83ff0bee4d2c52d886d24220ecc280943f09ba006c5118db7004a4fac22d81151bf6054c23d404181662982006c0b314c229bc00d8a23092a15041c08a5b145a28fc98b887d1142251453386610dfa1dc40068a6880471504537401b804606749ed80d70082006c011804d17c2053c5a68c4f02122e5a026c0d7008202cc011814f009a023c5a78c5d02122e62047c04d01662f8a035c0b317310136011814f092a010406b8d8b17ae2e9c011814f092a2f5caf8929f11e6010406b811911024b8c011814f01ae22f45f84041845a008c06b801b0c7e02cc1b58543033a5f5c9af840f246e053401180b3295e08b406b809f0daa006c31f873b0a860674334935f1cee0dd2011c0d7003618fc059802306d60104035808f24a2050c17f82db05b201342a1408f8c7e0daca22804080d756eca224041813e008c047877506d6540431f873b29ee010438a872b2a0e506c7f18263048e00643ef95a08083008c047836b0c7e027c3ba94f727b2010417c80d70daa006c39d80c105fe362c1c181ed0d6e119c035935701aa0744731406b80460dac06082ff05b61adc06b809f020a18fc3ba94f727b2006c17c950101661cecb9785dd00d6150a060c023013e1dd4a7b836b2a0218fc0c9826904c6075c060838d2a4200b41d640c180460304047c0b30522149c04f80230eea100c1b5863f288a006c011836b0c7e027c3ba840327b20be406b80b303da023c1fc872b2a0e037406a8fef1e6e3f8c2a1838d2da626ba047d50101ae027c36a801b01661cec10081932a423cdc7f1818f0a8600b4b4d845880831fac011c02300825bac1b580df01ae006c05985430562023c585889d1b16085c0b7408f803656d448f40238046010600d96eb052202cc29380d70e760e0c146854280470a4405985270e76035c00d8543051a008c1fc96592dd6027c3ba836b01be18fc0d382e7008253b412a946323a22162020c0b306d6035cbea8a6114de294c51f8a651b7a2972011c2910166149c00d96eb14be027c1b580df01ae1b5439d871506560cb43958273035602ac2288543011e0a34203838303da069c44e845708aa02c41ce802307a6010424383a307f9010606f893714c6090439d825d01ca15148a391691e62010485740e59cba402c072906281bf027c39680df0e760c841fc40df813e1cec1b583210275035e3b7809e81830dac00c409f821a027c00180c1013e006c0598e4701ae06a4a55896901be1ce40908c411862316462986e7091e071462b877128ea31744fe8b4e82430544bae8c2f26f60bc206fc96901662f9c5ef8bed17c22f8c023824b0aea2fc206bce47003625a4045801b0596027c31f80d70a9e1d943b483631551035e04f80c980ba1dfa060c36b28365f5434480c8813f0dac06097990166298400d8a6b01821dc404f866d087a0dac531841b01ae011c53740d79522242c4878a9d152a12546788577177a1b2c67e819e8183006c535843d06f603040648a5d0036297c24a87370dce0dac5318a65038a29a2064c77f06d6022c31f873b26d6506c0eb920b2faa0e9410e9667045a08cca3186fd0492121a060c0b314aa30c2043c6e71686500498b84ff153221ec55f86610f95009e39d86d50df6072a00dd4ab0036009c3b8831a804f3f8400dc36b052202cc39d86fb004e021c00d80c10192102429340c1852202cc2068526810f5bac0af84ce8037006c3ba824d17c9009e01780270191006e29e82910166149c20d86fb010e1cec139836b03561caca0d832d06561cb400d81490eea1dbc31f80df01ae099492883b9057208b45bd8e2301820adc659826b1a0210b41e9824700ce042c09080ab194e049e83e8bea81af1dd43b7836b0482362c1c181ed29de53b4a7b80d71e5e402c8dd91b7228a3e242bf87dd02660f9ca8240df9e6e098c1178246810f1bec3ba836b011618fc059873b010e356ca7c821504a2049c39883911042037a093c36b0eea1cec6ad821504a253e431f80b32b960cdc06fcf37043d021e3b7836b0c7e1cec043838307725112043c01b02921dbc1b5829101661cec043807109f213ec1908e510a4e08ac6c581272331021e0a486fb0ede) (ReplayFast.packedGroup 6 0x35743a9808f01660c7c045873b087619a423980af068e0dd4b4d87a701c61c4c46287bf299e2d92037c04d001a018c00d80251aba1d4c053808f0166010439d848125b202ec3348f7717960d1c07e80f705ea33044ac83010c7248745e34063804a020c037804d00c61d4c047853d010e01ca041c04d004a01bc03187530c7a01040068319197a328a037c025016603c4026808f063e022c02085fb0eae0bbc04382e905ee020c046812d00de150c053809f05ca0fd4ae9408d811617ec3ab82e9008202cc6ad809f0a85020e04780870cd214f404e806f809a01b40128d8b0489013604780b3004a0c7c045804d01e2580c3a8891900c6020c39880a900de3ed42c283ef0a7a0f2a037c0b1011e013400680251232022c078960301061cc43a880630eaa02cc0b4808d295e053c020801b2b6a150c33482c71b164eb47c0827900dd02c60ce802481530094059852701621a7a041c04d004a003404789190eaa02cc0788169011a053c020801b0df21becaa995b5243a53542ed819d1f660a6c13c8d4100df0cbc0bd90d0809b020c012873b0eaa035c026819d00de037c05480b3004a02ec047831f295e022c39d81690912093c37c802281bf19a404780b3004a0c7c39d8d9302d20bd424440a98082006c7af968c80df1d4403740238cd2010419595b71b860a940118615079a37ea053c08f004a022c059873b0df2379a04ec0b30896150a041c7550a7a029c012800d0166022c39d808f0df6093c0b4808d010601b4a57801b01ae09bc077863d06ea199425282b31f6a1b0c17f82bf064a1cac2798ca7085a3a4c2bf8bb307ca065c401809d126e02a43d383ab02b9035e714800c814f0094059808f295e010400d80f909f612fc29387510e5a0bec053842d09e614f4a7c40a7811e03e4059802501161bec39d800d06ea1cb417d81bb109a13ec25f8ca7041613e426d824f02d202340368705063e053c020801b07be3a4c2bf83ad07ca075428180a701c20b1c1478665054635c47ac827f02fe0e3c89284632eba2c0c65d40b18eaa02cc012808b011e1bec39d863d049e0c7cb01891929aa5cd403e80b107be0eb4a6988cb05fa1b0c7da853d094902c6020853d1ab5029e31e804100361cec23b806f058e6032047c00d000600340128041003603042a0808f058e413c33380a71aba328c078812d008232f2053c025011602cc39d875101ad023e00680250182023c46085550ea21da4031408f8166009406085411c8e022c39d808f0c7a029c29f80b10cce035e3b283748163010400d80b315c63d9c1918b4320ed029e02085fe811f02cc01280c10a82391c04580410e76029c04c8c7d0a7e023c0208481003600340598cbd15c6358c1918f2505563bd2053c0c10a7e02cc012801b0182391c045873b095a023e333808f02d21d94127408f8702364a012c025011e02c406080a70082006c2ed808b0e760c0a060c0410efd02c604780b11e120032058c025011e029c3b780410046006c2ed82c701661cec29382150696044435b95530df600b410d96ad2d365a3480440a782760032047c01b008200942ed800d0e76023c72382b10df6085448f408f811e00343aa8840811f023c012800d00061d5400d80410bb60ba404f873b010e029c21f95b505ee49d43a982ef00360104163826f00460034059873b0a862c2c0d2843b07260a1c22284072d3a1f74b748b871dda3a4c4e48b6b1942249a053c01b0082176c045873b07d1027e39d829f004d00960068025013e1d544d2409f801a009449f408f811e003204cc041001a006c5f5835915f1023e3b78002810f1cec1904025801a006c059806d010e2b84578808f004a2bfa047c01b01662bc40208af90ede150457d8aeb168614fc577408780da010405980870ede15040478bed17d62f8c5ee8b430ad5023e3b7800d011e054429f876f001a247c045873b00061d940fc960312d22c7a047c041001a02cc62c8c570a7e041c62084e500062aa2043c00d0082006c059808717c6317462b86a12e8e2e62043c00d011e0d64043408f80821dfc036800d123e022c39d8bf117d6191c31082a9167e2e2c95288f10ba222ac5ed863d011e1be40fc80990b3a19c4a60845b17ba5da405d853d2986442a04cc6652da607ac01f81e7052a08e4149843518ed023e0068bf100822fac5c592a50ba22f6c31e808b17d2023c37d8099013e1674093829d0e61027e1ea853d17b9026637d873b0235023e5f48bf100822fac5c592a511e222ac0598be12b6a33c4b818b0b17ba0ffc1b794b30cd2023c3378e0517bd023e32383fb0ce1021e020800d010e32041c78334810f021c0068151011e2f4c5e1408f801a05441138c4f05e212ac4404087801a05441138087174e226c40d929f2b9a5bb2043c00d02a2080c3238335014e14f4bfc84050c4501b6020800d003602cc1458af317ca318c6288c6906b205441798b9a80831dc4020406381661cec236404180821c14006800300ba06140c894130635010602087750ee23212026c0b30a8501063ba800d00ba01045f6804786ce06140c89412808302cc62c800d060a2e8a012c30515b10036006801b1445003652e8025001a1dbc52f86fb008229bc02383670319011e012877514d218843b78a6f0c8e01040068a5f14a6089c1218e30804b003452f8e3114d6))) (q (ReplayFast.packedGroup 6 0x2c12093c00b18e1048600585b4822b002c71d411380163dca086c00b277d0426005957e81fb002c2f340f780164da2077c00b0ef503a6005878081cb002c1b640e180162bf206fc00b1749035e0058b5a819b002c51540c78016293a060c00b14d902ee00585288167002c63c40b180162b2a057c00b17dd02a60058c2a814f002c626409f8016349a04ec00b190d02660058cd0811f002c63f408d801614b2043c00b19b5020e005852a80ef002c39f853905061df2037c47d2f5101b60278ccd09be0d5420a841705be00c2035c5390019003e25b800e80cf0f941f38b7080c70824af6405580165b8a029c143067501360058a968027002c633400f801e004c7c34047801630f2020c00b18b500e6a3e944915b5009e0cd964e804b002c5f0835d1899008e52f8a6f14c6296c5338b4114b1006e2138aee801b1df4005c0b30046002c0068527062100360ce8023001602cc29383968017008c1b3808b016618f400585590072003492387670709003601c801b0082008c1b3800d00165d3c163863d1c120094059823b047a26fc013855501e2535401885411ab60862013c039029e022c011800b0ede5d3c013863d0166014c020801b06462b8c13b8f668073008c1b3800b0eda504a005c02306ce0b5c020873b0efe01c401c8237008e008c01c873b05ae0d9c020877f001610fc07480f100ed002e01180390476008c01c823706ce1ad424b873b05ae0c94020877f00e2006c0ec800b008f006c02082c7004e02cc011836700a60094006893f15520c8c26e89f08017006c0208023007208dc163823d0d6a0b5c1b3808b001a1cec3bf8071004e02cc0298025029e093c27581c905620e7c2ce872b13965964140819b001613746238c4f1c3e2e5a01cc02305ae0d9c7db4027804e008c045836705d5009e0208418804b011c011c0230322009c020800d00460be400d9715007214fc0c280b3004a0e3c645908e804b01340138041001a008c17c801b2e2a00e429f806d0a7a061401280b300aa30b462e846302a2424202ac04d004e0104006802305f2006cb8a80390a7e01b429e8025016601548b38335285101360208023007214fc036853d035202cc5f58bdd17c61f5c5f84027804600e4006853f01821bec0c7818500820be400d971501161cec0318027053601346f7921d057e08043aa8bae804f018c01c800d0a7e030429e8041003602cc3bc8ae3066a1d1459f929f00ce009c246931717b9019e011818f030a010417c801b2e2a0b640f684b3001a1d540c1404d8072008c29f80c10df6063c026804105f2006cb8a873b00ce0a6a031c04d004600e429f80c10df6063c02082f900365c5439d8d8b0536018c033c1eb0fb608e4033802700020b6c1e284350e522002031c041001a008c17c801b2e2a063c14d80390a7e030437d853d030a0094045873b272e37bc90e82bf04021d5451994ff19790156059827f004606a402086230fae0e3a026c18b004500e601195011c16008c026876f0166150c0c8818f030a009402082f900365c54045873b00c600e40358d8b0536335c5c68dc300aa16440fc406b801a42bc7988175237a1d548cd4039801a008c17c804d03221dbc0598543030a010400d971501161cec03582010df2370c01c81a10082008c17c801b2e2a1d548b540558cd2335c15080551b8608d41e1803080730034158801b00820c8c26e80b315c601343b7877900de08345fc4035a11e41147f8912b1f1a45948b39151006a07f47ea80c7007101be020801b019a13741914063804601343b780b30a8600340c88185004a010417c801b2e2a018c0358611175e5bd43a887550032398cbb480990cde3ad439581e105f501ae026876f056201ac26e8bdf0ade30fa035cc4f172e0dcc5f040638046003402681910ede02cc2a1818f030a009402082f900365c547168d8b19ae303c0318755013236b2031c025001a008c0c28c0f0166149c31e804d0ede150cbb4806303220ac402082f900365c54a8081a901161cec1c394c324da4f84b4d80f311961d5412385491b5a12344438ec51d6a4a6413f866f0a1a3df4788404d801a008c15880252a0206a404580b30e764c3402681850006150c3b2820112d236b42a48099110e4a640318463183a307c1788bdc80c742dc80981711e7d0136020870c804b010401195010e9e15043bf8023008254043a7853d0046003406e950700360104a80874f0a82064c410845b05f25c540d482b1004a0134035854b110e1e143a2836f1b16370c4658d3306ae0cfc5c5404d804a1bbc01180412a021d3c2a082b108b606a42a588850f0a47843a292c1071d009601180412a021d3c2a082b108b606a45f880b318ba003400d854b110e055c57f4023811e1dbc0378063009a023c00680b3004a52bc04580410e7635748ee8753004632f42a1849b0df6093a011c00d009a00940598063295e0c7c047806f1aba020c3a980a7032e06749ac8cc103363a4c5e5826f0e7610ec334853d015e0d1c01187a701c625643df8a1280df01bc041c063009a0034012819d1edd01be026800d00c6006c0128d5d0ea602cc020819b00de3ddc827968d0cd203f479c406f804a065c006802500c601345e582a70b0e35743a980a7016652bc0208cc100de53e40f882a7033a0a6a037c06f04de01340068063004a) (q (ReplayFast.packedGroup 6 0x14e4030805680a3030cb92805100c3066c098405181865c940c2808506fa014400480e901021d94030809301561ab4aa0853f032e35540cd82ef05da005449b8431084a02e207fd1dd16ca003e462800f198103de50f8f4281733a4c3ac83310a820a2c92b8b6b056a272404b8379104e1ea405c87fb1df1024e061837d06ca0142030c0c30e820184074871d06fa01440498765076214fc07f8055224210c2061c5390a82015e0408a2d01ee0a2c0408b4f010a1874040894d12922d24324840508c6015c42788871172110422185470a9613dc68c853f07b2030c09b811710fe2d3207bc08101ad024e3b2837d052e0a64055805181ee56ac3b287410116099c9239413049e0144301809300620e2c02a843681ef504cae0808d010202142a0818509022d7c6518a2c8103020413780e18a9e0b1a040c08100de14e404280e104de03dc30e89f1010206a41548af10a822bac2318057257102063b6808102e603820bcc8fd12020f6c52d4173810a0aa413785410a7214fc0cb941306ae4f6c04280f715e22bbc4548aea810303840b995ab199a0d5c0a7826f0a7214fc9ed808501ee1874040417382e6039e042853f033614e42a081770182297c5308a5b01ce22a20bbc53902eb02ec04d4173810a038413785412ece14fc08382b100aa12cc0a294f903d9051652689c881c3038404285410a720dfc145853f27b618740a2817306be2bc4575856315d905ce30e864b0e9612a447188db08c61fcc95e8aeb183e307411282532be205b49cc8c1a828b296c511865714c10386145837f0a7215043b2808504ce4f6c24680a90082038498b86210ac104d6538899c82630df4183411b882a0d32081c29b1f0103ee7c181c081d70dbc7d94085810a30e2047c65309f902160428c5701d603ec04786d1190230045d040eb8a82021407d8331011e1b443998c57184e2e842ff849126960b4c43d929f282a239463a841315f20cf4c098c6c810b03ec198808f0a72320453480eb010a2e8207dc08f18c603ec640810318ae14dc2998c27189212c45344103811e03ec2f58c8081f7023c5f585410a72309c62b89dd0c56153c57c40e786ae504a066d19d201e05cc85840c78a0e3fba036c16300d903160c78cdc816f2edc1a040b586ba0212011d215004502c636b80770b9a0032055c26701c9024609e814480af4a643c194bf262d005e00b8a5e8047366416240178182040c060805714de1bb400b8a2d14a6276c476878300461a4ca064023802e28b4529805714de1bb44ed88ef14ba123c011401780ae030425a80170361008e1938a3e802f015c25a8a63015602d4156822d0122107453580230df2005a055c0570019024606082ad045a296420e856d14b5015e0608a6300ae1dcc53586e709ca150452d853914c214241fb8e3f0b3a4bec53340578a82296c53180c114d2212452e40178ee602ac0608057002e02442638a5114961e543e68b9c81231dcc0608057002e294c06392e711da1f343c193df14c9005e0558a53009a005c0428a6e80af1dcc0588a2d0b8e26c405b8189088e031c4d88773016228b42e380b70312015c9a180c114c60314bc283570312116c13d813105da024426d81af05c630c2062c3eb0189031e3b98a6e818b1cfc9788317050502de3b980b594de01345298a3f2fba288a058c0c101620904382866d14a628fc05a810d0caa1bbc95988f5018a076c0ef934314cd02d699e92e311ce23d4a2492b3153902c60558a53009a02c405a8a5109d2288205ad33d25c623d49598a6e816302c406680c70caa53a2056c66d01d1025e52b80670366474a040c0b501ee2b8caab95f08087010c06f40798f561fea03bc0010e6101be05b93da80d7597403c8e0a80c71b6c08e84b30159013e39e86f70235010e5978b931732195c56c403f807e149a00ac0bb00031c5439080150002010c027873f0a260b4412385172dd603ec03b85390a6e0e0c0068df10c6a09ac6898262809f1c5407d8001002a1cfc39680630942127c2838539009e0034176806e80c71c5439f872d002a0b44027c53902ed010e39f853308a1000639f80430a260ef438a82d1048e0f741338517002a0cac196872d0e560234026972d009e14e4006806302aa08e44e18001296e0af2031c3831b16466418690e723361514531404f88fe1944216813b001a28c43b68134808701ac3968715002a1dcc0bd817904ce0204176803d0e7e147428f804f085e039c0d18937093e126416b866d0e561c141589733034a2dac4e480431c063a7c04b8e93075e05d472f81c30af6196403181e70d0a52520bdc73f05de088424c807282f31cb400a806b0ee603940bbc53300e505d639f82c90001005600a832d0e56541c92880dd138601aa00ac715002a03ee28e8316819702a406b80df128a029a00ac0cb01f6127c39f8539001a06140c8806d031e062c29b832d0e2a1c84396870524a25404100820525ea4bc41d48d8b175e0052065c32b0e7e1c54396872b095e05d429c85130322062c0c7800d04ce0f7412382d125ea0b640f68d8b04c6013418e90551f363c8c8cd919f0196455a0bac73f0a72003433e84d882bb19f4342844c8017002c1444159801613220abc00b0371054e005853482a3002c7fa414d80163a1a0a4c00b164504ce0058452825f002c0c0412d8016) (ReplayFast.packedGroup 6 0xdbc3af88f11142006c03cc0210099006e29b8533041a52ac00d835f019602ca024c537002e14cc086820d295602741af801a808f074400080170e0a14dc299804721da43a424280170a6e14cc28b8079096e40acada813a807314e400b800b0a2e14cc29b82b101920004017873f0e0a102c22d8357001a0744023910300fe1444043803901ca08640dd8d8b07064fac879907921ee43441ce90dd0092034c10395b50b723f6a01cc5370a660834a5580570caa1d6c47888ed11e622843c1878501da04cc01c84fd160e2514588408786ae14dc61f84dd27ca43fc04f809880ff0d5c29b80170a66313c03ccbc100f2021c65a8bb5011e02d458693f917e901e605389c5188d011e02380a7188e30bc4e28c4e808f05fc2a280d10a2201fc230804713be30fc2428c7b091e4634327912710d5011e58788ef11da21a43c180a3008e30dc3a483b700f1028e25887e5016501fe61680a918361ba45874059ae660562017c5370a6600ba01ac11100b20852017c0010116102c22d803500fa0fbc01787310222016637c8376806b022c29c83cf0df201dc00681a2805f495c045807f074e0fbcb97873106021be41e8802f12a20762014c5052cb20162010c1bb0705002e28980210a66540470582f9081614e439f800d01de00040058187033e036cb97821706020dc412d80e4801714e40778001001a062c0c885370a26063c0c280210a66540470582f90e7e116c05881b7024a00a41e4800b006a10fc0d48129075a0cca01ac01708b6080cb97835506020dc4072814d03ae028a014c53901de0004006818b032214dc0c78185002e022ca808e0b05f200a4016802f006a01dc0e486f9079e028e89680c0806b00bc014818b032214e40778001001a14dc0c7818508161cfc22d859d087e06a402d817d0346028c16b82271caa3d2c075823f11ee3e9c01a8241072a0f8c0628b4501720cba058c18b002e064429c80ef001a048c00085370a26063c0c280210a66540470582f908161cfc22d80bf2b420e5492b846b001601d42f180b1075a00a401780c10b3a10fc02d82d716a203ac1208fa7006a32e41978cbf07c602e601980b90b62159407e8a768183178c03a846b08b6080cb978f3514ae0d5418080eb03b23e9c01a8cb9065e32fc12080330b6102c6077800d0e7e078401e80b10ae21adc101812d06e10086045950105f214cc20585390e7e116cb2c952127ce08040a1802d00560b6c92881b70a6e03540c883c9001a03bc00580010e22048c11781f1040603cc049835505ee3cdc0268102802f03041258a5f00421bb400b824714c1005e29b80170042288c52d862b04864db200bc24b002e4fe41258017046200843a08179049a296c0f281b907fe28b432a93a714c1093601088c914c1092e125853314c1092e010824700421bbc51f4021804229bc29f8016804329bc0bc802114b214e4530872514b9091e9e48a5c848723b43c1953714b905e60068051002e14c400680ad0e0a014400b8a63018218745308a5d2a6e238c46d88e510a622ac95e87850a7605e20a9c0ef02a65cba0dfc295037e605204fc3b7013d08ee29c80ee8473070470e81e683f705ac37b836283bb418c8a28fa522ce18e48c341af81861c8c00681af03ba1da40fd40858eda0032040c08101090146336805082bb057404240638cda018a044c089010908d6336938a833319b40cc423385820212025c04b0109016e02d8084845f10a4042407580ea0212115c36101090816102808483d307a40424021804202120acc159010900160028084844f40140424007800e0212112c48b010908867018084843f575c042421b8856021210cc47d0109085e238808480bb017404242139f7a0212108c66d0e9d083e73a8084841b0b3404242098c020212101c9c3010907fe224808482ab055404241fd894602120f6d2f5010907ae217808483cb0f8404240bd817a02120f1c47f010907863e6808483bf1b9404241dd8cda413a0edc66d2c49044e336811283ab19b426a403d807a02120e8c9b10109073e4da8084838b0ab404241c3adfa02120e0c285010906ee14180848373588c04241b384da02120d8c911010906be33694ee835b4d0c04241aba5ee02120d4c5cd01090036336800c8347171c04241a18ee602120cfc68901090636343808483131a1404241878cfa02120c1c67b0109060633c808482fb19dc042417b8cbe02120b9c65d010905ae32d8084826f196404241318c6a0212091c633010904663178084822f175c04240e98baa0212073c66d0bb5038615d808481871a3404240938d1e021202bc05701261dcc06b8b5d145a038446d91e102320dbc9ed8ad106be030c5a68533165e05aca0b8b4a81c3035c516947f27be2b443878b528187015c049877316ba035c1eb936d16722d3a05ccb8116de13745bb409380ae28b4049808116b9024e3ac80ee8103008404440798d2a12e202bc051010a28b45ae80d700ae15345a6405780ae28b406b93db15a20d7c042805116ba191c2998b2f169e1bbc3c4405780a202141b78057145a035c18a811880c3022c0e182e480af2d74028c05701c20df49ed837d046e199c02b80510102176c1cd8541041e14fc0f18cbd00c2048c3ac833111a646e47d68f4100f20de2030c37d01cd015e03085410a725c9402b40618a82)))) (q (q (ReplayFast.packedGroup 6 0xac1128181089a010c6f8802106860392015c00900ba045c0d185150a721cfc0158df1006a0e0c16b843e806b002408b81a3006a14e439f9733038a01e438880ab19c500d600481f303fe22ea015c5330a6e002429c81a500563ffc0df815503e500ae5c980df172a2e9c2588b96801b00b4003800b001214ccada85150a6e005402e802b00860bdc04587310df2002401a873f0246079c0c387050019009e0f9849303e90036013800c806b002410182571a2603941a18df08057001c004801500ba022c39886f92e5e00b409185332b6a14e439f8151029210b410d8e1911ee00ac03d810f0a0e00d40de82fc806b141c072834301b100ae003842d01161cc437c80090222078c01580e3006a0bdc0238194806b07dc04587310df25cbc382800900960bf40248ee5127e2aa40e98f4b009a3dc401a80cf02fe449201ad02b02565572016c0bb000d0056003802d002a5d7a016c0350322063c0c580070176064c17c95010012048c0a192510116001c39f85390a66102c00584332a420804016802b075a073c3ce870300ea077401e8d8b05ee504a01ac08d000d008e004805c800f008c78480070052000a003c0ef00463c2417782f70116002400381c3007a00d42a191f9041e0b0c5bc4035801203e4172807f031a10c2011c0070046050c92880090386064c10280ef04420824218801b0a8606a403f402381161cf404a400780823c240048007008e0bbc17b8ccf0136022c001803d005259640d3842507060d94b7b824902221bec01682b100460ebc422819f170e3bb438280091f72030c1f98e9316d6397c2a2935b292d00a600481a0800f01047848ccf00060c8404d80411e120bdc17796e9134a081c01482b12b6a10944228035034e011c6678003001206841c1834300ae3bb41748007006d00d67768e5b07e603dc4e483e30776151401985690f1e1e8cb88907f0f36529c22e80a0800f00240c18007031a208caa08111006a512c81f4037884a396c4d296e9001236cc7ad80450a8a05b401b89831e82063407d4029813601046678f0905de000c17b8009007a1c1402396e9134a081c72d82e9011612d407c82e503de3bb408b818d03465964ab080290f8a07cc1f98b871cc236cc2a2805e808f002402c40459efe09d488840418286010404d80090112001408882ef0316022c004802d01ea011429e86fb01f20b944b181a3009d011617782e905ee00240c881a102864944045854300d605cc0229501032611641e6969b03461cc2022c61521820d540724041828600249288191000a01b417b811f21820392013c03700663bda004c009015900364228e5d1e1e427410383291012203498c8261008a4b1c1e983cf012d002600680870011007e24f80ba8013007ca8085410422014401380e50e7a002432095190ed2079c204840d0252010486092512b76050c180404183ae1272004c01f0dee1cf40458201003e54042a082110012059200fc009003e14fc04388412b6a5d9a00fc177001300243ac800c8013002429f800c8013007c04e801f0dee0144045802701ca00240a785410516027c05780df0152035c08481150452206405b88a1115601040658077016616742e281272981007e03180270c3a0d5c3a588db257a1bdc0138047030a1504028808b01ca053c3b4853906c619044698723003e117c8ee406382ce187401383570e96236c90692bd029e2e9c62795f118ba018c0b1861d06ae1d2c46d92bd189e57c462e873f174e483447188ab10a603945f884c311362d7411185f10bee0214208866907423612042cc2d08c65304220859d07661fc42424063829e0d5c1b7834527fe2fc2023c08f001a028c01380e505d2022cb5782ef0e7a1bdc39881cb008e150404287690a72065c1b194af04be19049d687230336018a051c02701ca003404fc6670dee1cf4116808b0a720e040cd837504be0a8203fd65927c2261c4b1404f87da0f2c1f78730808f146c05d40439ade0c3c88d4027814e003401386f700a2022c023804f0e62150402195cb0e7a028c29c853f010a1da4ada81a706c601fc32080e7042901fe0418b671945009e37b808b008e013c3988043043a150439e81f90146076c0cc82351a2604e429c86670a1e009c0418f088087010c29c819b02e9010e021854100a2022c37b873d0146011c29c853f2b6a041c39880850ed25d9ca21807f1c0e020c391806280871504023873d0dee014404581f90146021404f81470085027e04f804680871cc402685390ed214fcada81a702d2364c7038fab0085029e00680470e7a1bdc13940a3808e050c006809f8e7a1bdc10a40498e62119442c4047808e012405d8d5c809306140244099a8260132024c0bb0322504c024804d2a020414089801904221272047c0510019021e29c80ba80ff022c127831f018d01260248d5d030a3182024c0bb008f14e4006403983aa0084072834303d6023405d800b0b1d00861b2802080371ca4104400b8036071c00d800b0a72116c00680258a261cfc04587290e260c8413380250a2e005c39f8533028237c40ae820302aa00be6c58ad4804b102c39f838302aa08ac101401b8016005c29c8533056203240178039001a005c39f85330a2e102c0e880470036504c012804d0376362c1b4816f2cb20e2200dc53300922f0400b840b0e7e) (q (ReplayFast.packedGroup 5 0x1cfc11c4019801a022c000800903f50056006832d00f60004004819d0336065c0d58d8b03e601547ab400d8046002e0c28000800f015400040039bc6475c6c74001800602ec001800d0036002400c81b30002005417c9501004204c400385330382102c09b81f3079e56bc00595a1023606dc09e818f0a26042c012400b8002005403780210a72362c1c180030032002c003842d0c2100960948100800700940068009000204c40018268804b005400080192a020024098819f0186506c3d24019802a00640468003801200940d08002804b000400a806f0042001c1c18f6080430054006800902f60084000401b8036181c00a8001001a0024010c0e1031e0644150401b8e7a1d040038d8b0706360c6dd81711a850056004805d002a02ec0038840802b0004b758007002a145442040158012000439f81a1037600b2000c00d000e0024000802501ca04b43a081a1002a210405d808d081600e200ac001001a06440964001800e04ec004801503420be4006941d009a001c630802b02f6000417f8d330d7a04640d481e72e5e566c410801a80030024add950700021cac06e80830246024a00ac2f9001a50740268007001203bcbaf8a390e7a14e40b58d3305b60b6408c8c61007e079a006c007004204ec0178021001a18543098007001206840728015047a08dc16b88410176023402b80010a6e002c180858f0b1a06bc05e835a805f008430a860b0c26001c00481e903762104043802d800e0e0c017402b800e0e0c0268cfe804300343058603000e00240d082f9031e0644010802b009a039463080051cc6362c01695bb2b36054c17f402d8116002403a81cf034634cc0fe8092805700840038191031e0be411b8057223230345a281cd026a32fc21081711df50086004800d000e06440c7818b05f2068430a860b0c2609040f481bb1a5a362c010825904ae5bd465f8cdd027e0abc3fe87f90f661e8c015832f0ff63d347b4803b1f2900ae00495070e5603740d840218012003400386150c1607a40d086130376362c17c8d2d0322063c0c58005004200ac0fe872b036100ae3098615001206ec30581e9000e350465f812e804356eca04400d8c2a184c0038009004200340118025295606ec6c585392ebe0be429f8d2d0006024405d8c61023a055c2638120804b00940728009010203ba012c021000e0264630808701dd0086004819100b900561a18383045a0392006c0030476001c05d80cc800f002400a805d005a0004003808d005a14cc0048539000e005402e800d028e13d4012400d805a14ccada8007001200540a8800d031a002c00481230a66059c28a85390e7e) (ReplayFast.packedGroup 4 0x6d41cc401b801205cc001821305ae022c3a0818d01d2068cbe39367096611642038082800f006437c86fb0e26001c00d800b00060024006800102c61bec38a87130562001c03983490e221be43a08187031205240f38b6b01ee476c0cd81970466019c019846b1d262724422843b2d761e9c3c78fb904160bdc4ac401b80060004004800d001601cc1a482d7033607b402b80270965005600580030062133c00f8072801b068404040038002003407880030221003600a8029001900660ce8000802b00040c28007002a03940008009033a066c9ac81ab1b1500560008007030a3572001c00d0002002403d832d0006039400a8d3305fe06a416d972f0296357405d808d02c2072200ac00100aa01f4006832d000603940a3808b0012068400a80532e6a06340d487a50009005600481230009000e0048003033e00240988019000603846c5800d065a022c00080150d525cbcb9a80c3030e006c078814302ce0d1c28b824480370c0412d82fe802b000c00480e1002a486cad7814b028e0024098801901c2362c10f801b01764d6200dc00900021cfc1678415043235c200ac00d065a01ec0458009035a068c37c891d0149000e004813100320034196807b0116000400a81ad034604dc37c8d2d03621cc40a58147003602ec00183748037))) (q (ReplayFast.packedGroup 3 0x474008401580161cc44e482ef01fd004e00182d70e8256ac0388014801f000c004800d001600140a4819f0002001c00c816302be0b5c04580bb099e01a417280f905de0bb45b291dd05ba4e1c5e5800305ae022c00587410002065c0f7800e800b001c00c800b00060024000816305ae022c3a0814f000a02ec032806906ae03e400d818d0352016c1ff8013292a066c109814500ad004e6198c5f15e6004c62886270039006e002800305ae0064003808b00d20194001800102be133c16b808b0e8200240cd81ef042607440304005800e00640058003001200040b1808b033608cc10980570036077c04180050616) (q (ReplayFast.packedGroup 1 0xb5c04587410032001c1338005030e06240cf8149001e0ac4009834908de066c0cb8233089e10ec0d981d1010600540da872d1e723f0c2f188c5178e) (ReplayFast.packedGroup 0 0xb80032956002c004805d0e0a002c0018009001a00040b1815b02be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39712 : (runProg 6 (evenMask 217) (s39712,get4 s39712 0) p39712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6011 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h70 h78 h79 h90 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7128,(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z4624 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5573,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6414,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3741,Z7305,(R u68 Z174 68)⟩,⟨Z1156,(R (R Z4849 u78 78) u106 106),Z1156,Z1156⟩,⟨(R Z2077 u112 112),(R (R Z5649 u32 32) u96 96),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2898,(R Z6714 u70 70),Z2898,Z2898⟩⟩,⟨⟨Z436,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7470 u46 46),Z436⟩,⟨(R u90 Z1338 90),(R Z5131 u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5802,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 Z3039 121),(R Z6811 u70 70),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4369 u32 32) u96 96),Z7691,(R u79 Z733 79)⟩,⟨(R u79 Z1599 79),(R Z5292 u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2635,Z6134,Z2635,Z2635⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),Z6961,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3601,Z7179,(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4753 u78 78) u91 91),Z1018,Z1018⟩,⟨(R Z1946 u46 46),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),Z6470,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z251,Z3789,(R Z7349 u46 46),Z251⟩,⟨Z1179,(R Z4873 u78 78),Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z5679,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R Z6735 u70 70),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,(R Z4040 u78 78),Z7525,Z523⟩,⟨Z1404,(R Z5176 u112 112),Z1404,Z1404⟩,⟨(R u111 Z2336 111),Z5854,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u128 Z3091 128),(R (R Z6835 u46 46) u70 70),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4426 u32 32) u96 96),Z7742,(R u111 (R u79 Z749 79) 111)⟩,⟨Z1736,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2668,Z6200,Z2668,Z2668⟩,⟨Z3380,Z6996,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7223 u46 46),Z88⟩,⟨Z1076,(R (R Z4802 u78 78) u91 91),Z1076,Z1076⟩,⟨(R Z1998 u47 47),(R (R Z5617 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2789 117),Z6542,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,Z7412,(R u4 Z335 4)⟩,⟨Z1221,(R Z4895 u78 78),Z1221,Z1221⟩,⟨Z2219,Z5728,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6755 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4184,Z7592,(R u68 Z581 68)⟩,⟨Z1473,(R Z5225 u106 106),Z1473,Z1473⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z5994 u70 70),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6870 u46 46) u70 70),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4448 u32 32) u96 96),(R Z7799 u46 46),(R u65 Z851 65)⟩,⟨Z1799,(R Z5476 u91 91),Z1799,Z1799⟩,⟨Z2692,Z6270,Z2692,Z2692⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,Z7255,(R u4 Z157 4)⟩,⟨Z1120,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨Z2035,(R (R (R Z5633 u32 32) u96 96) u112 112),Z2035,Z2035⟩,⟨(R u117 Z2843 117),(R Z6614 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z384 u70 70),Z3876,Z7439,(R Z384 u70 70)⟩,⟨(R u90 Z1315 90),(R (R Z5102 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2246,(R (R Z5768 u106 106) u112 112),Z2246,Z2246⟩,⟨Z2999,(R Z6780 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7648 u46 46),(R u79 Z640 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5251 u112 112),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2576,Z6054,Z2576,Z2576⟩,⟨(R (R Z3235 u47 47) u64 64),Z6919,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z938,(R (R Z4468 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1834 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,(R Z6334 u46 46),Z2717,Z2717⟩,⟨Z3493,(R Z7078 u46 46),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3582,Z7135,(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z4667 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3760,Z7323,(R u1 Z186 1)⟩,⟨Z1161,(R Z4854 u78 78),Z1161,Z1161⟩,⟨(R Z2081 u112 112),Z5654,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u128 Z2903 128),(R Z6719 u70 70),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z462,(R Z4008 u78 78),(R Z7479 u46 46),Z462⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨Z2295,(R Z5821 u112 112),Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R Z6819 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4380,Z7700,(R u79 Z737 79)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩,⟨Z3341,(R Z6967 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,Z7191,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4765 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),(R (R Z5605 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),Z6494,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3799,(R Z7358 u46 46),(R Z302 u15 15)⟩,⟨Z1186,(R Z4878 u78 78),Z1186,Z1186⟩,⟨Z2152,Z5694,Z2152,Z2152⟩,⟨(R u121 Z2931 121),(R Z6739 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4136,Z7568,(R u4 Z551 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5184,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z5903,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u128 Z3095 128),(R (R Z6844 u46 46) u70 70),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z758,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7755 u46 46),Z758⟩,⟨(R Z1760 u106 106),(R (R Z5447 u91 91) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,Z6214,Z2672,Z2672⟩,⟨Z3386,(R Z7005 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,(R Z7234 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z4807 u78 78) u91 91),Z1088,Z1088⟩,⟨Z2010,(R (R Z5621 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u53 Z2809 53),Z6550,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R Z7419 u46 46),(R u4 Z345 4)⟩,⟨Z1231,(R Z4902 u78 78),Z1231,Z1231⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R (R Z6760 u46 46) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4201 u32 32) u96 96),(R Z7601 u46 46),(R u68 Z589 68)⟩,⟨Z1481,(R (R Z5236 u32 32) u96 96),Z1481,Z1481⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6006 u70 70),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6888,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z887,(R (R Z4453 u32 32) u96 96),Z7810,Z887⟩,⟨Z1813,(R Z5485 u91 91),Z1813,Z1813⟩,⟨Z2700,Z6286,Z2700,Z2700⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,Z7263,(R u68 Z162 68)⟩,⟨(R Z1126 u70 70),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨Z2050,(R (R (R Z5637 u32 32) u96 96) u112 112),Z2050,Z2050⟩,⟨(R u117 Z2848 117),(R Z6638 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3880,Z7446,(R u1 Z395 1)⟩,⟨(R u90 Z1320 90),(R (R Z5115 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2254,(R Z5774 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3003 57),(R Z6784 u70 70),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4322 u91 91),Z7655,(R Z650 u78 78)⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨Z2583,Z6068,Z2583,Z2583⟩,⟨(R u128 (R u111 Z3245 111) 128),Z6923,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨Z950,Z4536,Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6354,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,(R Z7154 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),Z6450,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3775,Z7337,(R u65 Z214 65)⟩,⟨Z1165,(R (R Z4859 u78 78) u106 106),Z1165,Z1165⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),(R Z6724 u70 70),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4012 u78 78) u106 106),(R Z7497 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1351,(R Z5152 u106 106),Z1351,Z1351⟩,⟨(R Z2320 u46 46),(R Z5838 u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3083 128),(R Z6824 u70 70),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4398,(R Z7723 u46 46),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1703 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6162,Z2659,Z2659⟩,⟨Z3355,Z6977,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7197,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z4773 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u70 70),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u117 Z2781 117),Z6506,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3806,(R Z7366 u46 46),(R u79 Z316 79)⟩,⟨(R Z1206 u32 32),(R (R Z4885 u78 78) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2161 u46 46),Z5699,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6743 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4144,Z7578,(R u4 Z560 4)⟩,⟨Z1447,(R Z5210 u91 91),Z1447,Z1447⟩,⟨(R u111 Z2439 111),(R Z5962 u70 70),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3102,(R Z6851 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4434 u32 32) u96 96),Z7770,(R Z780 u15 15)⟩,⟨(R Z1764 u106 106),(R Z5461 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2678,Z6238,Z2678,Z2678⟩,⟨Z3413,(R Z7032 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,Z7243,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R (R Z4812 u78 78) u91 91),Z1099,Z1099⟩,⟨(R u111 Z2018 111),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2819 53),Z6570,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3860,Z7425,(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5060 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2228 111),Z5752,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2952 57),(R Z6768 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,Z4206,Z7634,Z609⟩,⟨Z1497,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6014 u46 46) u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 Z3198 128),Z6901,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4457 u32 32) u96 96),Z7825,(R u90 Z899 90)⟩,⟨Z1817,(R Z5498 u91 91),Z1817,Z1817⟩,⟨Z2706,Z6306,Z2706,Z2706⟩,⟨Z3469,Z7066,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,Z7294,(R u68 Z166 68)⟩,⟨Z1132,(R Z4838 u78 78),Z1132,Z1132⟩,⟨Z2056,(R (R Z5641 u32 32) u96 96),Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R Z6658 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,Z7451,(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),(R (R Z5119 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2264,(R Z5779 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3013 57),(R (R Z6789 u46 46) u70 70),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R Z4340 u91 91),Z7667,Z657⟩,⟨Z1564,(R Z5274 u106 106),Z1564,Z1564⟩,⟨Z2602,Z6082,Z2602,Z2602⟩,⟨(R u128 Z3292 128),Z6934,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4566 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6374,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3527,Z7109,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7168 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1919,(R (R Z5597 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2753,Z6456,Z2753,Z2753⟩⟩,⟨⟨Z236,Z3782,Z7343,Z236⟩,⟨Z1174,(R (R Z4864 u78 78) u106 106),Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z5674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),(R Z6731 u70 70),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4031 u78 78),(R Z7508 u46 46),(R Z515 u15 15)⟩,⟨Z1363,Z5163,Z1363,Z1363⟩,⟨Z2326,(R Z5844 u112 112),Z2326,Z2326⟩,⟨Z3087,(R Z6830 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z745 79),Z4410,Z7735,(R u79 Z745 79)⟩,⟨Z1726,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2663,Z6182,Z2663,Z2663⟩,⟨Z3373,(R Z6988 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z7217,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4778 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1976 u70 70),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z323,Z3827,(R Z7384 u46 46),Z323⟩,⟨Z1211,(R Z4890 u78 78),Z1211,Z1211⟩,⟨(R Z2210 u47 47),(R Z5715 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),(R Z6749 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4160,Z7586,(R u4 Z566 4)⟩,⟨Z1469,(R Z5219 u91 91),Z1469,Z1469⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z5978 u70 70),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6863 u70 70),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7783 u46 46),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5470 u91 91) u106 106),Z1787,Z1787⟩,⟨Z2684,Z6254,Z2684,Z2684⟩,⟨Z3420,Z7047,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,Z7250,(R u4 Z153 4)⟩,⟨Z1107,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z2026,(R (R Z5629 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 Z2833 117),Z6594,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,Z7432,(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2239,(R Z5758 u106 106),Z2239,Z2239⟩,⟨(R u121 (R u90 Z2976 90) 121),(R Z6773 u70 70),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4228 u112 112),Z7644,(R Z625 u15 15)⟩,⟨Z1508,(R (R Z5244 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6034,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3211,Z6910,Z3211,Z3211⟩⟩,⟨⟨Z913,(R (R Z4464 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z5506 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,Z6322,Z2713,Z2713⟩,⟨Z3473,Z7072,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3735,Z7298,(R u68 Z170 68)⟩,⟨Z1146,(R Z4844 u78 78),Z1146,Z1146⟩,⟨Z2062,(R (R Z5645 u32 32) u96 96),Z2062,Z2062⟩,⟨Z2892,(R Z6674 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3990 u78 78) u91 91),(R Z7457 u46 46),(R u65 Z427 65)⟩,⟨(R u90 Z1334 90),(R (R Z5123 u32 32) u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2276,(R Z5783 u106 106),Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R (R Z6802 u46 46) u70 70),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z664,(R Z4354 u91 91),(R Z7678 u46 46),Z664⟩,⟨(R (R Z1577 u15 15) u32 32),Z5282,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2611,Z6110,Z2611,Z2611⟩,⟨(R u128 (R Z3312 u96 96) 128),Z6941,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4588 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R Z5547 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3545,Z7118,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,Z7131,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),Z4636,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5582,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z6416,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z3756,(R Z7316 u46 46),Z175⟩,⟨Z1157,(R Z4851 u78 78),Z1157,Z1157⟩,⟨(R Z2078 u112 112),(R (R Z5650 u32 32) u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u128 Z2899 128),(R Z6715 u70 70),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z440,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7474,Z440⟩,⟨(R u90 Z1339 90),Z5134,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2292 u106 106),Z5804,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3050 u91 91),(R Z6813 u70 70),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4370 u32 32) u96 96),Z7692,(R u79 Z734 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5294 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,Z6136,Z2639,Z2639⟩,⟨Z3331,Z6964,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,Z7182,(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨Z1947,(R (R Z5602 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2758 53),Z6473,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z253,Z3793,Z7353,Z253⟩,⟨Z1180,(R Z4875 u78 78),Z1180,Z1180⟩,⟨(R Z2131 u106 106),(R Z5687 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),(R Z6736 u70 70),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4044 u78 78),Z7533,(R Z543 u91 91)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5177 u112 112),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2346,Z5864,Z2346,Z2346⟩,⟨Z3092,(R Z6839 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4427 u32 32) u96 96),Z7746,(R u111 (R u79 Z750 79) 111)⟩,⟨Z1739,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1739,Z1739⟩,⟨Z2669,Z6202,Z2669,Z2669⟩,⟨Z3382,(R Z6997 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z7228,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1077,(R (R Z4804 u78 78) u91 91),Z1077,Z1077⟩,⟨(R Z2001 u47 47),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z6546,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z3835,Z7413,(R u4 Z339 4)⟩,⟨Z1224,(R Z4896 u78 78),Z1224,Z1224⟩,⟨(R u111 Z2220 111),(R Z5732 u112 112),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2944 121),(R Z6757 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4193 u91 91),(R Z7593 u46 46),(R u68 Z583 68)⟩,⟨Z1475,(R Z5228 u112 112),Z1475,Z1475⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z5996 u70 70),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3158,(R (R Z6874 u46 46) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z859,(R (R Z4449 u32 32) u96 96),Z7803,Z859⟩,⟨Z1803,(R Z5478 u91 91),Z1803,Z1803⟩,⟨Z2693,Z6274,Z2693,Z2693⟩,⟨Z3428,Z7056,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,Z7259,(R u4 Z158 4)⟩,⟨(R Z1123 u70 70),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z2038,(R (R (R Z5634 u32 32) u96 96) u112 112),Z2038,Z2038⟩,⟨(R u117 Z2844 117),Z6622,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,Z3877,(R Z7440 u46 46),Z387⟩,⟨(R u90 Z1316 90),(R Z5108 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2247,(R (R Z5769 u106 106) u112 112),Z2247,Z2247⟩,⟨(R u57 Z3000 57),(R Z6781 u70 70),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7650,(R u79 Z641 79)⟩,⟨(R (R Z1526 u26 26) u32 32),Z5252,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2580,Z6058,Z2580,Z2580⟩,⟨(R Z3237 u47 47),Z6920,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z940,(R Z4516 u106 106),Z940,Z940⟩,⟨(R u4 Z1836 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,(R Z6336 u46 46),Z2718,Z2718⟩,⟨Z3495,Z7080,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,Z7139,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4669 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3761,(R Z7328 u46 46),(R u1 Z193 1)⟩,⟨Z1162,(R Z4855 u78 78),Z1162,Z1162⟩,⟨(R Z2082 u112 112),Z5657,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2904,(R Z6720 u70 70),Z2904,Z2904⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4009 u78 78) u106 106),Z7481,(R Z464 u26 26)⟩,⟨Z1346,(R Z5141 u112 112),Z1346,Z1346⟩,⟨(R (R Z2316 u46 46) u47 47),Z5824,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3074 u64 64),(R Z6820 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4382 u106 106),(R Z7701 u46 46),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1694 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6150,Z2648,Z2648⟩,⟨Z3351,Z6972,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7192,(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R Z4766 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1952,(R (R Z5606 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z6498,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3800,Z7360,(R Z303 u15 15)⟩,⟨Z1195,(R Z4879 u78 78),Z1195,Z1195⟩,⟨(R Z2157 u46 46),Z5695,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6740 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4137 u32 32) u96 96),Z7569,(R u4 Z554 4)⟩,⟨(R u90 Z1435 90),Z5188,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2398 u78 78) u112 112),Z5923,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u128 Z3096 128),(R Z6846 u70 70),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z771,(R (R (R Z4431 u32 32) u96 96) u106 106),Z7757,Z771⟩,⟨Z1761,(R Z5448 u91 91),Z1761,Z1761⟩,⟨Z2673,(R Z6218 u46 46),Z2673,Z2673⟩,⟨Z3388,(R Z7018 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,Z7236,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z4808 u78 78) u91 91),Z1090,Z1090⟩,⟨(R u111 Z2011 111),(R (R Z5622 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2810 53),(R Z6554 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,Z7421,(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R Z4903 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z6764 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4202 u32 32) u96 96),(R Z7619 u46 46),(R u68 Z590 68)⟩,⟨Z1487,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1487,Z1487⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6009 u70 70),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6889,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4454 u32 32) u96 96),Z7818,(R Z888 u26 26)⟩,⟨Z1814,(R (R Z5490 u91 91) u112 112),Z1814,Z1814⟩,⟨Z2701,Z6294,Z2701,Z2701⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R Z7279 u46 46),(R u68 Z163 68)⟩,⟨(R Z1127 u70 70),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z2052,(R (R Z5638 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2857,Z6646,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z396 1),Z3881,Z7447,(R u1 Z396 1)⟩,⟨(R u90 Z1322 90),(R (R Z5116 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2256,(R Z5775 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3010 57),(R Z6786 u70 70),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R (R Z4330 u91 91) u106 106),(R Z7656 u46 46),Z653⟩,⟨(R u90 Z1544 90),(R Z5268 u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2585,Z6070,Z2585,Z2585⟩,⟨(R u128 Z3246 128),Z6927,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z956,Z4552,Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6358,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3501,(R Z7103 u46 46),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7158,(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),Z6453,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3776,Z7338,(R u65 Z218 65)⟩,⟨Z1166,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1166,Z1166⟩,⟨(R u57 Z2093 57),(R Z5667 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R Z6725 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4016 u78 78),Z7499,Z493⟩,⟨Z1352,(R Z5154 u106 106),Z1352,Z1352⟩,⟨(R u111 Z2322 111),(R Z5839 u112 112),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u128 Z3084 128),(R (R Z6825 u46 46) u70 70),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4400,(R Z7728 u46 46),(R u79 Z742 79)⟩,⟨Z1706,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1706,Z1706⟩,⟨Z2660,Z6170,Z2660,Z2660⟩,⟨Z3357,(R Z6978 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R Z7198 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4775 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1973 u70 70),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u117 Z2782 117),Z6510,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z317,Z3808,Z7370,Z317⟩,⟨(R Z1207 u32 32),(R (R Z4886 u78 78) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2162 u46 46),Z5703,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),(R (R Z6744 u46 46) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4151 u106 106),Z7581,(R u4 Z561 4)⟩,⟨Z1449,(R (R Z5215 u91 91) u112 112),Z1449,Z1449⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z5966 u70 70),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6852 u46 46) u70 70),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4437 u32 32) u96 96),(R Z7772 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,(R Z5462 u91 91),Z1765,Z1765⟩,⟨Z2679,Z6242,Z2679,Z2679⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3684,(R Z7244 u46 46),(R u4 Z149 4)⟩,⟨Z1100,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u111 Z2020 111),(R (R Z5626 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2820 53),Z6578,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3861,Z7428,(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z5067,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2232 111),(R Z5755 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2954 57),(R Z6769 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z619,(R Z4214 u106 106),(R Z7639 u46 46),Z619⟩,⟨Z1498,(R (R Z5241 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6016 u46 46) u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3199 128),Z6902,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4458 u32 32) u96 96),Z7835,(R u90 Z901 90)⟩,⟨Z1818,(R Z5500 u91 91),Z1818,Z1818⟩,⟨Z2707,Z6310,Z2707,Z2707⟩,⟨Z3470,Z7069,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,Z7295,(R u68 Z167 68)⟩,⟨Z1134,(R (R Z4839 u78 78) u106 106),Z1134,Z1134⟩,⟨Z2057,(R (R Z5642 u32 32) u96 96),Z2057,Z2057⟩,⟨(R Z2881 u64 64),(R Z6660 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,Z7454,(R u65 Z421 65)⟩,⟨(R u90 Z1329 90),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2266,(R Z5780 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3014 57),(R Z6791 u70 70),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z658,(R (R Z4344 u91 91) u112 112),Z7668,Z658⟩,⟨Z1566,(R Z5275 u106 106),Z1566,Z1566⟩,⟨Z2607,(R Z6086 u46 46),Z2607,Z2607⟩,⟨(R u128 Z3295 128),Z6935,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4568 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),Z5538,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7173,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4708,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6458,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z248,Z3784,Z7344,Z248⟩,⟨Z1176,(R (R Z4865 u78 78) u106 106),Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z5675,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6732 u70 70),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4032 u78 78),Z7510,Z517⟩,⟨Z1367,(R Z5165 u112 112),Z1367,Z1367⟩,⟨Z2328,(R Z5845 u112 112),Z2328,Z2328⟩,⟨Z3088,(R Z6832 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4420,Z7736,(R u111 (R u79 Z746 79) 111)⟩,⟨Z1729,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1729,Z1729⟩,⟨Z2665,Z6186,Z2665,Z2665⟩,⟨Z3375,Z6992,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7218,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4779 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z6534,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3828,(R Z7388 u46 46),(R u79 Z327 79)⟩,⟨Z1212,(R Z4891 u78 78),Z1212,Z1212⟩,⟨(R Z2212 u47 47),(R Z5716 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),(R Z6751 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4166,Z7588,(R u68 Z574 68)⟩,⟨Z1470,(R Z5220 u91 91),Z1470,Z1470⟩,⟨(R u111 Z2444 111),(R Z5982 u70 70),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6864 u70 70),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4444 u32 32) u96 96) u112 112),Z7785,(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5471 u91 91) u106 106),Z1788,Z1788⟩,⟨Z2689,Z6260,Z2689,Z2689⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3707,Z7251,(R u4 Z154 4)⟩,⟨Z1113,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z2030,(R (R Z5630 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6602,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3873,Z7434,(R u68 Z377 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5092 u91 91) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z6774 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4236,Z7645,(R u79 Z637 79)⟩,⟨Z1509,(R (R Z5245 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6038,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6911,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z917,(R (R Z4465 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1828 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,Z6326,Z2714,Z2714⟩,⟨Z3488,Z7073,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3737,Z7301,(R u68 Z171 68)⟩,⟨Z1151,(R Z4845 u78 78),Z1151,Z1151⟩,⟨Z2066,(R (R Z5646 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u128 Z2893 128),Z6682,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3994 u78 78),(R Z7464 u46 46),(R u65 Z428 65)⟩,⟨(R u90 Z1335 90),(R (R Z5124 u32 32) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2278,(R Z5787 u106 106),Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R Z6806 u70 70),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,(R Z4358 u91 91),(R Z7683 u46 46),Z666⟩,⟨(R u79 Z1593 79),Z5283,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2613,Z6118,Z2613,Z2613⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R Z6942 u46 46),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4596 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5562,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6402,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3546,Z7122,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7132,(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z4648,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5583,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6418,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3758,Z7320,(R u1 Z176 1)⟩,⟨Z1158,(R (R Z4852 u78 78) u112 112),Z1158,Z1158⟩,⟨Z2079,(R (R Z5651 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u128 Z2900 128),(R Z6716 u70 70),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z453,(R Z4003 u78 78),(R Z7475 u46 46),Z453⟩,⟨(R u90 Z1340 90),Z5136,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2293 u112 112),Z5808,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3052,(R (R Z6814 u46 46) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4372 u32 32) u96 96),(R Z7693 u46 46),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u1 Z1663 1),(R Z5296 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6138,Z2645,Z2645⟩,⟨Z3337,Z6965,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3603,(R Z7184 u46 46),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R Z4763 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),(R (R Z5603 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6478 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z254,Z3794,Z7356,Z254⟩,⟨Z1181,(R (R Z4876 u78 78) u112 112),Z1181,Z1181⟩,⟨Z2140,(R Z5691 u112 112),Z2140,Z2140⟩,⟨(R u57 Z2929 57),(R Z6737 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4130 u91 91),(R Z7562 u46 46),Z546⟩,⟨(R Z1418 u26 26),Z5179,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2382,Z5865,Z2382,Z2382⟩,⟨Z3093,(R Z6842 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4428 u32 32) u96 96),(R Z7750 u46 46),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1744,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨Z2670,Z6206,Z2670,Z2670⟩,⟨Z3384,Z7003,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,Z7229,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R (R Z4805 u78 78) u91 91),Z1079,Z1079⟩,⟨(R u111 Z2005 111),(R (R Z5619 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2807 53),Z6548,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,Z7414,(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R Z4898 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2221 111),(R Z5734 u112 112),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2945 121),(R Z6758 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4194 u91 91),Z7599,(R u68 Z586 68)⟩,⟨Z1476,Z5229,Z1476,Z1476⟩,⟨Z2472,(R Z5998 u70 70),Z2472,Z2472⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6879 u46 46) u70 70),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z864,(R (R Z4450 u32 32) u96 96),(R Z7804 u46 46),Z864⟩,⟨Z1805,(R Z5479 u91 91),Z1805,Z1805⟩,⟨Z2694,(R Z6278 u46 46),Z2694,Z2694⟩,⟨Z3430,Z7057,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,Z7260,(R u68 Z160 68)⟩,⟨Z1124,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z2044,(R (R (R Z5635 u32 32) u96 96) u112 112),Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z6630,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,Z7442,(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),Z5111,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2248,(R (R Z5772 u106 106) u112 112),Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z6782 u70 70),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z644,(R (R (R Z4319 u32 32) u91 91) u96 96),Z7653,Z644⟩,⟨(R u90 Z1531 90),Z5255,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2581,Z6062,Z2581,Z2581⟩,⟨(R u128 (R u111 Z3243 111) 128),Z6921,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨Z941,Z4524,Z941,Z941⟩,⟨(R u4 Z1837 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6342,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3496,Z7095,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7140,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z4672 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R Z6434 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3762,Z7333,(R u65 Z212 65)⟩,⟨Z1163,(R Z4856 u78 78),Z1163,Z1163⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨(R u128 Z2905 128),(R Z6721 u70 70),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4010 u78 78) u106 106),(R Z7484 u46 46),(R Z466 u26 26)⟩,⟨Z1347,(R Z5148 u106 106),Z1347,Z1347⟩,⟨(R (R Z2318 u46 46) u47 47),Z5833,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3075 u64 64),(R Z6821 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4384 u106 106),Z7713,(R u79 Z739 79)⟩,⟨(R u65 Z1698 65),(R (R Z5424 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6154 u46 46),Z2649,Z2649⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7193,(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R (R Z5607 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6500,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,Z3801,Z7364,Z304⟩,⟨(R Z1203 u32 32),(R (R Z4883 u78 78) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2158 u46 46),Z5696,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6741 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4138 u32 32) u96 96),(R Z7574 u46 46),(R u4 Z555 4)⟩,⟨(R u90 Z1436 90),(R Z5208 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z5954 u70 70),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u128 Z3097 128),(R Z6848 u70 70),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z773,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7759 u46 46),Z773⟩,⟨(R Z1762 u106 106),(R Z5451 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2675,Z6226,Z2675,Z2675⟩,⟨Z3390,(R Z7023 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,Z7238,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R (R Z4809 u78 78) u91 91),Z1093,Z1093⟩,⟨(R u111 Z2012 111),(R (R Z5623 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2817 53),(R Z6556 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3858,Z7423,(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),(R Z5058 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2225,Z5748,Z2225,Z2225⟩,⟨(R u57 Z2949 57),(R Z6766 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4203 u32 32) u96 96),(R Z7628 u46 46),(R u68 Z592 68)⟩,⟨Z1495,(R (R Z5238 u32 32) u96 96),Z1495,Z1495⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6010 u70 70),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3183 u46 46),Z6892,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u90 Z892 90),(R (R Z4455 u32 32) u96 96),Z7821,(R u90 Z892 90)⟩,⟨Z1815,(R (R Z5492 u91 91) u112 112),Z1815,Z1815⟩,⟨Z2703,Z6298,Z2703,Z2703⟩,⟨Z3451,Z7063,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,(R Z7283 u46 46),(R u68 Z164 68)⟩,⟨(R Z1128 u70 70),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z2053,(R (R Z5639 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2859,Z6654,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z3882,Z7448,(R u1 Z398 1)⟩,⟨(R u90 Z1325 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2259,(R Z5776 u106 106),Z2259,Z2259⟩,⟨(R u57 Z3011 57),(R Z6787 u70 70),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,(R (R Z4332 u91 91) u106 106),Z7661,Z654⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5270 u106 106) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2600,Z6074,Z2600,Z2600⟩,⟨(R u128 (R u111 Z3247 111) 128),(R Z6928 u46 46),(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4556 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6362,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R Z7159 u46 46),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R (R Z5595 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z6454,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R Z7339 u46 46),(R u65 Z219 65)⟩,⟨Z1167,(R (R Z4862 u78 78) u106 106),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z5669 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R Z6726 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z503,(R Z4027 u78 78),Z7502,Z503⟩,⟨Z1353,(R Z5158 u112 112),Z1353,Z1353⟩,⟨(R u111 Z2323 111),(R Z5841 u112 112),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u128 Z3085 128),(R Z6827 u70 70),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,Z7733,(R u79 Z743 79)⟩,⟨Z1712,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1712,Z1712⟩,⟨Z2661,Z6174,Z2661,Z2661⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,Z7205,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4776 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u70 70),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u117 Z2783 117),Z6514,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3823,(R Z7379 u46 46),(R u79 Z321 79)⟩,⟨(R Z1208 u32 32),(R (R Z4887 u78 78) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R Z5708 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z6746 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4152 u106 106),Z7582,(R u4 Z563 4)⟩,⟨Z1450,(R Z5217 u91 91),Z1450,Z1450⟩,⟨(R u111 Z2441 111),(R Z5970 u70 70),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6857 u70 70),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4438 u32 32) u96 96),(R Z7778 u46 46),(R Z784 u32 32)⟩,⟨Z1770,(R (R Z5464 u91 91) u106 106),Z1770,Z1770⟩,⟨Z2680,Z6246,Z2680,Z2680⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3691,Z7248,(R u4 Z151 4)⟩,⟨Z1103,(R Z4818 u78 78),Z1103,Z1103⟩,⟨(R u111 Z2021 111),(R (R Z5627 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2821 53),Z6581,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3863,Z7429,(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),Z5072,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2233 111),(R Z5756 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2973 121),(R Z6770 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4216 u106 106),Z7641,(R Z620 u15 15)⟩,⟨Z1499,(R (R Z5242 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6022 u70 70),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u128 Z3200 128),Z6904,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4461 u32 32) u96 96),(R Z7838 u46 46),(R u90 Z905 90)⟩,⟨(R u4 Z1822 4),(R Z5501 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z6314,Z2709,Z2709⟩,⟨Z3471,Z7070,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3732,Z7296,(R u68 Z168 68)⟩,⟨Z1135,(R (R Z4842 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2059,(R (R Z5643 u32 32) u96 96),Z2059,Z2059⟩,⟨(R Z2883 u64 64),Z6666,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,Z7455,(R u65 Z422 65)⟩,⟨(R u90 Z1330 90),(R (R Z5121 u32 32) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2267,(R Z5781 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R Z6798 u70 70),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z660,(R Z4346 u91 91),(R Z7674 u46 46),Z660⟩,⟨Z1568,(R Z5276 u106 106),Z1568,Z1568⟩,⟨Z2608,Z6094,Z2608,Z2608⟩,⟨(R u128 Z3301 128),Z6936,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4578 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5542 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6382,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3540,Z7113,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7175,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R (R Z5599 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6460,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z249,Z3786,Z7347,Z249⟩,⟨Z1177,(R (R Z4867 u78 78) u106 106),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5676,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6733 u70 70),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4036 u78 78),(R Z7518 u46 46),(R Z518 u15 15)⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨(R u111 Z2332 111),(R Z5851 u112 112),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u128 Z3089 128),(R Z6833 u70 70),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4422 u32 32) u96 96),(R Z7737 u46 46),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1734,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2666,Z6190,Z2666,Z2666⟩,⟨Z3376,Z6994,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z7220,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4780 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6536,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,Z3829,(R Z7393 u46 46),Z330⟩,⟨Z1215,(R Z4893 u78 78),Z1215,Z1215⟩,⟨Z2213,Z5721,Z2213,Z2213⟩,⟨(R u121 Z2941 121),(R Z6753 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4172,Z7590,(R u68 Z577 68)⟩,⟨Z1471,(R Z5221 u91 91),Z1471,Z1471⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5986 u70 70),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6865 u46 46) u70 70),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4445 u32 32) u96 96),(R Z7787 u46 46),(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5472 u91 91) u106 106),Z1789,Z1789⟩,⟨Z2690,Z6262,Z2690,Z2690⟩,⟨Z3424,(R Z7049 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3708,Z7252,(R u4 Z155 4)⟩,⟨Z1115,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1115,Z1115⟩,⟨Z2032,(R (R Z5631 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u117 Z2835 117),Z6606,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,Z7435,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z5095 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z5760 u106 106),Z2243,Z2243⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6775 u46 46) u70 70),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4314 u91 91),Z7646,(R u79 Z638 79)⟩,⟨Z1510,(R (R Z5246 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6042,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3233 u64 64),(R Z6913 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4466 u32 32) u96 96),Z922,Z922⟩,⟨(R u4 Z1831 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z6329,Z2715,Z2715⟩,⟨Z3489,Z7076,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3738,Z7302,(R u68 Z172 68)⟩,⟨Z1153,(R Z4846 u78 78),Z1153,Z1153⟩,⟨Z2068,(R (R Z5647 u32 32) u96 96),Z2068,Z2068⟩,⟨(R u128 Z2894 128),(R Z6694 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7468,(R u65 Z430 65)⟩,⟨(R u90 Z1336 90),(R (R Z5125 u32 32) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5790,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 Z3036 121),(R Z6808 u70 70),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R Z4366 u91 91),Z7688,Z669⟩,⟨Z1594,Z5286,Z1594,Z1594⟩,⟨Z2623,Z6126,Z2623,Z2623⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z6944,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4599,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z5570 u112 112),Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z6406,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3547,(R Z7124 u46 46),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R Z7133 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z4665 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R (R Z5587 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z6422,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3759,Z7322,(R u1 Z180 1)⟩,⟨Z1160,(R Z4853 u78 78),Z1160,Z1160⟩,⟨(R Z2080 u112 112),(R (R Z5652 u32 32) u96 96),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u128 Z2902 128),(R Z6718 u70 70),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4004 u78 78),Z7477,(R Z461 u26 26)⟩,⟨Z1342,(R Z5138 u106 106),Z1342,Z1342⟩,⟨(R (R Z2294 u106 106) u112 112),Z5815,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3072,(R Z6818 u70 70),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z736 79),Z4374,Z7699,(R u79 Z736 79)⟩,⟨(R u65 Z1689 65),(R Z5297 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6142,Z2646,Z2646⟩,⟨Z3339,Z6966,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,Z7189,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4764 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),(R (R Z5604 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z3795,Z7357,Z281⟩,⟨Z1182,(R Z4877 u78 78),Z1182,Z1182⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z6738 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,Z7567,(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),Z5183,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z5868,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3094,(R Z6843 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4429 u32 32) u96 96) u106 106),Z7754,(R u79 Z752 79)⟩,⟨Z1750,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1750,Z1750⟩,⟨Z2671,Z6210,Z2671,Z2671⟩,⟨Z3385,Z7004,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,Z7233,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1087,Z1087⟩,⟨(R u111 Z2008 111),(R (R Z5620 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2808 53),Z6549,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,Z7418,(R u4 Z341 4)⟩,⟨(R Z1230 u96 96),(R Z4899 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2222 111),(R Z5736 u112 112),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z2946,(R Z6759 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),Z4198,Z7600,(R u68 Z587 68)⟩,⟨Z1479,(R (R Z5235 u32 32) u96 96),Z1479,Z1479⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6002 u70 70),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3180 u64 64),Z6886,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4452 u32 32) u96 96),Z7806,(R Z885 u26 26)⟩,⟨Z1808,(R Z5484 u91 91),Z1808,Z1808⟩,⟨Z2697,(R Z6280 u46 46),Z2697,Z2697⟩,⟨Z3441,Z7058,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,(R Z7261 u46 46),(R u68 Z161 68)⟩,⟨(R Z1125 u70 70),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2047,(R (R (R Z5636 u32 32) u96 96) u112 112),Z2047,Z2047⟩,⟨(R u117 Z2847 117),Z6634,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,Z7444,(R u1 Z392 1)⟩,⟨(R u90 Z1319 90),Z5114,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2249,(R (R Z5773 u106 106) u112 112),Z2249,Z2249⟩,⟨(R u57 Z3002 57),(R Z6783 u70 70),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z645,(R (R (R Z4320 u32 32) u91 91) u96 96),Z7654,Z645⟩,⟨(R u90 Z1533 90),(R Z5261 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2582,Z6066,Z2582,Z2582⟩,⟨(R u128 Z3244 128),Z6922,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z942,Z4531,Z942,Z942⟩,⟨(R u4 Z1838 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6350,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R Z7141 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z6442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7334,(R u65 Z213 65)⟩,⟨Z1164,(R Z4858 u78 78),Z1164,Z1164⟩,⟨(R u57 Z2086 57),(R (R Z5665 u106 106) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R Z6722 u70 70),Z2908,Z2908⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4011 u78 78) u106 106),Z7492,(R u90 Z469 90)⟩,⟨Z1349,(R (R Z5150 u106 106) u112 112),Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u47 47),Z5834,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3078 u64 64),(R Z6823 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4392,(R Z7719 u46 46),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1700 65),(R Z5427 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6156 u46 46),Z2658,Z2658⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7196,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4772 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2780 117),Z6502,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3803,Z7365,(R Z306 u15 15)⟩,⟨Z1205,(R (R Z4884 u78 78) u112 112),Z1205,Z1205⟩,⟨(R Z2159 u46 46),Z5698,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6742 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4140 u32 32) u96 96),Z7576,(R u4 Z557 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2438 111),(R Z5958 u70 70),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3098,(R Z6850 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4433 u32 32) u96 96),(R Z7764 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),(R Z5460 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2677,Z6234,Z2677,Z2677⟩,⟨Z3412,(R Z7027 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,Z7242,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z4811 u78 78) u91 91),Z1098,Z1098⟩,⟨(R u111 Z2014 111),(R (R Z5624 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2818 53),Z6562,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3859,Z7424,(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),Z5059,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2226 111),Z5749,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2951 57),(R Z6767 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,(R (R Z4204 u32 32) u96 96),Z7633,Z599⟩,⟨Z1496,(R (R Z5239 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2507,(R Z6011 u70 70),Z2507,Z2507⟩,⟨(R u128 Z3197 128),(R Z6897 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4456 u32 32) u96 96),(R Z7823 u46 46),(R u90 Z895 90)⟩,⟨Z1816,(R (R Z5493 u91 91) u112 112),Z1816,Z1816⟩,⟨Z2704,Z6302,Z2704,Z2704⟩,⟨Z3454,(R Z7064 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R Z7288 u46 46),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨Z2055,(R (R Z5640 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2878,(R Z6657 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R Z7449 u46 46),(R u65 Z415 65)⟩,⟨(R u90 Z1326 90),(R (R Z5118 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2261,(R Z5778 u106 106),Z2261,Z2261⟩,⟨(R u57 Z3012 57),(R Z6788 u70 70),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,(R Z4336 u91 91),Z7665,Z655⟩,⟨Z1553,(R Z5271 u106 106),Z1553,Z1553⟩,⟨Z2601,Z6078,Z2601,Z2601⟩,⟨(R u128 Z3291 128),Z6933,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z966,(R Z4560 u106 106),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6370,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3505,Z7108,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7163 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z6455,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z225 u70 70),Z3780,Z7341,(R Z225 u70 70)⟩,⟨Z1172,(R (R Z4863 u78 78) u106 106),Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R Z5671 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),(R (R Z6727 u46 46) u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4028 u78 78),Z7503,(R Z514 u15 15)⟩,⟨Z1358,Z5162,Z1358,Z1358⟩,⟨(R u111 Z2325 111),(R Z5843 u112 112),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3086,(R Z6829 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4408,Z7734,(R u111 (R u79 Z744 79) 111)⟩,⟨Z1724,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1724,Z1724⟩,⟨Z2662,Z6178,Z2662,Z2662⟩,⟨Z3372,Z6986,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z7209,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4777 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u70 70),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u117 Z2784 117),(R Z6518 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3826,Z7383,(R u79 Z322 79)⟩,⟨Z1209,(R Z4889 u78 78),Z1209,Z1209⟩,⟨Z2198,(R Z5714 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z6748 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4156,(R Z7584 u46 46),(R u4 Z564 4)⟩,⟨Z1453,(R Z5218 u91 91),Z1453,Z1453⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z5974 u70 70),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6861 u70 70),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7782,(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1782,Z1782⟩,⟨Z2681,Z6250,Z2681,Z2681⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,Z7249,(R u4 Z152 4)⟩,⟨Z1104,(R Z4822 u78 78),Z1104,Z1104⟩,⟨(R u111 Z2023 111),(R (R Z5628 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2822 53),(R Z6586 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,(R Z7430 u46 46),(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5088 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u111 Z2234 111),(R Z5757 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2974 121),(R Z6772 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4220,Z7643,(R Z621 u15 15)⟩,⟨Z1500,(R (R Z5243 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6030,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3209,Z6907,Z3209,Z3209⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4462 u32 32) u96 96),(R Z7844 u46 46),(R u90 Z908 90)⟩,⟨(R u4 Z1825 4),(R Z5504 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z6318,Z2710,Z2710⟩,⟨Z3472,Z7071,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3733,Z7297,(R u68 Z169 68)⟩,⟨Z1137,(R Z4843 u78 78),Z1137,Z1137⟩,⟨Z2060,(R (R Z5644 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u128 Z2890 128),(R Z6673 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3922 u32 32) u96 96),Z7456,(R u65 Z424 65)⟩,⟨(R u90 Z1331 90),(R (R Z5122 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2268,(R Z5782 u106 106),Z2268,Z2268⟩,⟨(R u121 Z3026 121),(R Z6800 u70 70),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z663,(R Z4352 u91 91),Z7676,Z663⟩,⟨Z1571,Z5279,Z1571,Z1571⟩,⟨Z2610,Z6106,Z2610,Z2610⟩,⟨(R u128 (R Z3311 u112 112) 128),Z6940,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨Z970,(R Z4579 u106 106),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z6386 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3543,(R Z7114 u46 46),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,Z7178,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4726,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R (R Z5600 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),Z6462,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z250,Z3787,Z7348,Z250⟩,⟨Z1178,(R Z4871 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z5677,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R Z6734 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4039 u78 78),Z7522,(R u79 Z520 79)⟩,⟨Z1403,(R Z5174 u112 112),Z1403,Z1403⟩,⟨(R u111 Z2334 111),(R Z5852 u112 112),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u128 Z3090 128),(R Z6834 u70 70),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4425 u32 32) u96 96),Z7739,(R u79 Z748 79)⟩,⟨Z1735,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2667,Z6194,Z2667,Z2667⟩,⟨Z3378,Z6995,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,Z7221,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1070,Z1070⟩,⟨Z1990,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1990,Z1990⟩,⟨(R u117 Z2788 117),Z6538,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z3830,(R Z7407 u46 46),Z334⟩,⟨Z1218,(R Z4894 u78 78),Z1218,Z1218⟩,⟨(R u111 Z2216 111),Z5722,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2942 121),(R Z6754 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4175,Z7591,(R u68 Z580 68)⟩,⟨Z1472,(R (R Z5222 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z5990 u70 70),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6869 u70 70),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4446 u32 32) u96 96),Z7797,(R u65 Z849 65)⟩,⟨Z1790,(R (R Z5474 u91 91) u112 112),Z1790,Z1790⟩,⟨Z2691,Z6266,Z2691,Z2691⟩,⟨Z3425,Z7053,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3710,(R Z7253 u46 46),(R u4 Z156 4)⟩,⟨Z1117,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z2033,(R (R (R Z5632 u32 32) u96 96) u112 112),Z2033,Z2033⟩,⟨(R u117 Z2836 117),Z6610,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,Z7438,(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5101 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R Z5766 u106 106),Z2245,Z2245⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6777 u70 70),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4316 u91 91),Z7647,(R u79 Z639 79)⟩,⟨Z1520,Z5247,Z1520,Z1520⟩,⟨Z2560,Z6050,Z2560,Z2560⟩,⟨(R (R Z3234 u47 47) u64 64),Z6917,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z935,(R (R Z4467 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1833 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z6330,Z2716,Z2716⟩,⟨Z3491,Z7077,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3739,(R Z7303 u46 46),(R u68 Z173 68)⟩,⟨Z1155,(R Z4848 u78 78),Z1155,Z1155⟩,⟨Z2072,(R (R Z5648 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u128 Z2896 128),(R Z6713 u70 70),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7469,(R u65 Z431 65)⟩,⟨(R u90 Z1337 90),(R (R Z5126 u32 32) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5800 u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z3037 121),(R Z6809 u70 70),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4368 u91 91),Z7690,(R Z677 u46 46)⟩,⟨(R u79 Z1595 79),Z5288,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,Z6130,Z2634,Z2634⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z6955 u46 46),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5571 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6410,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3550,Z7126,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39712 ok39712)
