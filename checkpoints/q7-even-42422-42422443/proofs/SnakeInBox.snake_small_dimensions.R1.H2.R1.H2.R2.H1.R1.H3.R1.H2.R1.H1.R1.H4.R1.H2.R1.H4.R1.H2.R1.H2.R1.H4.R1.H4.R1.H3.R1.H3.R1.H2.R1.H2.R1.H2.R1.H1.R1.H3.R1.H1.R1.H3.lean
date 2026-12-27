import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28438 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 138553498501172) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022431476434206768) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419347153) (lf 1153030366324899862) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5033271307) (lf 1135007170716205110) (lf 5033271307) (lf 5033271307)) (node (lf 93089501971846011145191444) (lf 9371972912422530613306) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 189124053770312) (lf 6051207673089068548108) (lf 189124053770312) (lf 189124053770312)) (node (lf 13872496543863466164312) (lf 8191183127821809025072) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 117656804851798) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 14630715482) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 693632414114856974) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1153030369009254462) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284114751620) (lf 138550008840236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1022424877082640398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355)) (lf 3162439))) (node (node (node (lf 1597575) (lf 837764092583575557) (lf 1597575) (lf 1597575)) (node (lf 11879669927) (lf 981884780365332534) (lf 11879669927) (lf 11879669927)) (node (lf 123709085556881) (lf 1044959920468590648) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007735) (lf 7305739400187512029210) (lf 1007735) (lf 1007735))) (node (node (lf 13758505101) (lf 13690830855) (lf 13758505101) (lf 13758505101)) (node (lf 105015777091751) (lf 1026943874033811532) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 7231952416195958210572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 8191291214212866113584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094669) (lf 1135032459483644004) (lf 10403094669) (lf 10403094669)) (node (lf 1040447) (lf 139653412798566) (lf 1040447) (lf 1040447)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 8560262135479863541828) (lf 3277079) (lf 3277079))) (node (node (lf 8486322021408760414342) (lf 9372080991117006307372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1022431474555158548) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 6936669408524805292054) (lf 2056363) (lf 2056363)) (lf 3293529))) (node (node (node (lf 1613957) (lf 100064618266676) (lf 1613957) (lf 1613957)) (node (lf 1071961176731369614) (lf 1135030263614505014) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 981902380672499858) (lf 1044959921273897028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 8191291202118238208026) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 1080981565829988430) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087639) (lf 1153035863212032012) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953151) (lf 7969849224932702535736) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 778255) (lf 123156845461548) (lf 778255) (lf 778255)) (node (lf 4094107697) (lf 8855473103149164445786) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 7674701296663068655630) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 140751447752784) (lf 3260721) (lf 3260721))) (node (node (lf 11879653541) (lf 102262634922036) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1022418280818081818) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 1153012774138593302) (lf 16175177933) (lf 16175177933)) (lf 3457381))) (node (node (node (lf 1646727) (lf 139646903238708) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 140752723837016) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 8191291207615796346916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243022085866012676) (lf 16107233392) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178115550791936065562) (lf 1144040757645852750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179345) (lf 6936651389728249266190) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304291885280) (lf 999900278654992440) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 1022413881831981068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205353373736) (lf 1153035863346249742) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 1532075) (lf 138546787237940) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114947140) (lf 124805576359972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 8560117995003019984918) (lf 17114734831) (lf 17114734831)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1135032458745249844) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 140749300326448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419314353) (lf 8560262110191096102934) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13624254603) (lf 981886982408585274) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 13690847308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 1153003977374351372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 7674692308155511570480) (lf 1040507) (lf 1040507))) (node (node (lf 972878684850667668) (lf 1035947770123173978) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723570810925) (lf 15436873830) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 6789140487533087719438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 1153040264614051902) (lf 3244301) (lf 3244301))) (node (node (lf 10847144904496058220550) (lf 981879284820557868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035937878814244998) (lf 124804099964942) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133264657432618) (lf 828743701471100948) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457357))) (node (node (node (lf 1335443) (lf 11543814188) (lf 1335443) (lf 1335443)) (node (lf 11879637135) (lf 119858981978166) (lf 11879637135) (lf 11879637135)) (node (lf 1008921229187940496) (lf 1022421581634715708) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 8191183115727181119514) (lf 811059) (lf 811059))) (node (node (lf 5301723147) (lf 1144026464464650316) (lf 5301723147) (lf 5301723147)) (node (lf 105015642841239) (lf 1026932873280389196) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868874) (lf 828739303424589836) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 1153043562209460272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10335977612) (lf 1135033558995271782) (lf 10335977612) (lf 10335977612)) (node (lf 8523341879) (lf 16912449656) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 7305739393590442262542) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 7969930297422576746566) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 12214255668) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1022401787874983958) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7674539171474529533974) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 319495) (lf 425991) (lf 319495) (lf 319495)) (node (lf 3288703017) (lf 1144014369366933558) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 124807858061382) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 8560289133987883630618) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1835141) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1080983764853276750) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418639) (lf 5534689832924518449166) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310257855) (lf 1153025970560024632) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375530511) (lf 1135001672419278892) (lf 6375530511) (lf 6375530511)) (node (lf 1441185969646010416) (lf 1135039062526099568) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 7305793436785970806798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 1153049062452035672) (lf 3424565) (lf 3424565))) (node (node (lf 15637815465) (lf 13690830900) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1022431474957811738) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 7674638250666331865110) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 1646725) (lf 100064618463286) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 17181728860) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 8560081975002093977638) (lf 8523800663) (lf 8523800663))) (node (node (lf 3691175955) (lf 1106040) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559963) (lf 119861129461846) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709958062288) (lf 7674521152677973508110) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162371) (lf 7674701321951836094524) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 11543363628) (lf 55528357437477) (lf 55528357437477)) (node (lf 918844288368394372) (lf 1022431474018287628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461608) (lf 140747018567694) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3350935)) (node (node (lf 1417261) (lf 15301640244) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1022418281623388198) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 8191201127926667378710) (lf 2089199) (lf 2089199)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 138546787582004) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1022420481854636088) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014896) (lf 1153043560464629782) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13624369291) (lf 1080966174210916410) (lf 13624369291) (lf 13624369291)) (node (lf 31339772698647) (lf 15034056780) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 7231862344203410636812) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089211) (lf 1153024870511509552) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091053) (lf 17047486590) (lf 16980091053) (lf 16980091053)) (node (lf 134705812644005) (lf 6936723447322287325198) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707747) (lf 1144037462198173740) (lf 100616656707747) (lf 100616656707747)) (node (lf 1646665) (lf 140754333843470) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 7674692292762348781588) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 1089541) (lf 981879285827190828) (lf 1089541) (lf 1089541)) (node (lf 16040468623) (lf 131953610063926) (lf 16040468623) (lf 16040468623)) (node (lf 8855446076609772716176) (lf 140752723607612) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 1153024869035114522) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 119855827861582) (lf 11879456911) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 14630469710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 7231979437793722482700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 7674692312553558081592) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 221207) (lf 1144052852743716988) (lf 221207) (lf 221207)) (node (lf 17114325175) (lf 981902374564741206) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777095) (lf 8191183109130111352846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 8560262136579375169606) (lf 3162407) (lf 3162407))) (node (node (lf 7046766629) (lf 1135007169977434164) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022431474689376278) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 1153006177068728342) (lf 8389501029) (lf 8389501029)) (lf 3244381))) (node (node (node (lf 1368199) (lf 15033491508) (lf 1368199) (lf 1368199)) (node (lf 11879686313) (lf 918836586618650682) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038389123694614) (lf 1022435876628267088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 6936804524210208047140) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (node (lf 12416630936) (lf 125359358771278) (lf 12416630936) (lf 12416630936)) (node (lf 123710025195735) (lf 8191020979543525720078) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099733975230) (lf 7969885253729721565240) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1135032458745413732) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1153029266276384782) (lf 66527500754985) (lf 66527500754985)) (lf 3408183)) (node (node (lf 3020251147) (lf 1035940071326974004) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 1044959918455324698) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6936804516513626652694) (lf 1957999) (lf 1957999)) (lf 3359083))) (node (node (node (lf 1384601) (lf 981884783385329718) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 9298122885732774887482) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 5534662810227242549260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1153024869840420902) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224218816401005428890) (lf 131955757547606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 8559964868217642598414) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 1153029269363392572) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 1135001672419491884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 140752723214348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 7010438369321756573716) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473729)) (node (node (lf 33538393350157) (lf 16912449588) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1022431475763118118) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 8191210135125922136086) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 1105925) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 837769594302578742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884082760) (lf 1022431476971077688) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9445818463007429755056) (lf 8191147086930162090010) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1207006484530044932) (lf 1135009369739460666) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93696104703966975552176150) (lf 13691191372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51133398278171) (lf 6936768482219049484300) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050675347548) (lf 1153025970023153712) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 1035953267547095140) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 139653278580836) (lf 516155) (lf 516155)) (node (lf 9003074085041039229092) (lf 1153012773601722382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293461) (lf 7969930296323065118788) (lf 3293461) (lf 3293461))) (node (node (lf 12282290339) (lf 1035922480349102124) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 1022418280415428628) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1153043560330412052) (lf 1958059) (lf 1958059)) (lf 3178841))) (node (node (node (lf 565253) (lf 1135001672419213317) (lf 565253) (lf 565253)) (node (lf 16040583311) (lf 963870383869182006) (lf 16040583311) (lf 16040583311)) (node (lf 6107586579) (lf 1022425980218163268) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 8191210137324945391642) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 131950455947342) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 983118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 191323345494092) (lf 7969885229540465754124) (lf 191323345494092) (lf 191323345494092)) (node (lf 14093884496544902398014) (lf 8560136028093227171896) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 188431) (lf 918828887084269612) (lf 188431) (lf 188431)) (node (lf 516157) (lf 9371981935014948159574) (lf 516157) (lf 516157)) (node (lf 135805189808295) (lf 846754801445732366) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 1153043563685855302) (lf 3375405) (lf 3375405))) (node (node (lf 11342766245) (lf 12482723892) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1044959918186889238) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 8560027923010472411158) (lf 8389500973) (lf 8389500973)) (lf 3514795))) (node (node (node (lf 1188989886728814596) (lf 138546787024901) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 16174686353) (lf 1135009369000886330) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 124809066020952) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549861) (lf 1153022670682914852) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1080989262411497550) (lf 1531963) (lf 1531963)) (node (lf 123160269373654) (lf 6051207674188580175886) (lf 123160269373654) (lf 123160269373654)) (node (lf 141304359002337) (lf 8191291218610912624696) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11208532131) (lf 8855274919476792344620) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1144040757646000230) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1153030365788028942) (lf 66527500738633) (lf 66527500738633)) (lf 3178809)) (node (node (lf 11611234467) (lf 639028) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1022420480512458788) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 7674674279463350894614) (lf 8523735143) (lf 8523735143)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1080963975187660854) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1135030263882940474) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 6936804530807277813808) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198214) (lf 17046757502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124077) (lf 15034171482) (lf 4094124077) (lf 4094124077)) (node (lf 1876195) (lf 7010456380421731205134) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 1044938474623041596) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834057990211) (lf 1022407284896333838) (lf 47834057990211) (lf 47834057990211)) (node (lf 893003) (lf 7010501419716539875348) (lf 893003) (lf 893003)) (lf 3195205)) (node (node (lf 90673421238059478307651596) (lf 123159932780596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1022418282294476848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363505) (lf 8191237156723686408214) (lf 141303419363505) (lf 141303419363505)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 139653010145332) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1022435874480783408) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347121) (lf 8191291199919214952470) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9597722763) (lf 12483338298) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 9372026955618059157562) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 6789077436038792790028) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164280) (lf 8560118009296671146032) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 1135024762163740679) (lf 12416393365) (lf 12416393365)) (node (lf 4094074925) (lf 138553095848026) (lf 4094074925) (lf 4094074925)) (node (lf 59930430971941) (lf 8191048001141289992206) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326217) (lf 8191291221909447508030) (lf 3326217) (lf 3326217))) (node (node (lf 1026915284316102788) (lf 139649520484396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98531217821735768226848774) (lf 1022425976594284558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 7010591491709087449108) (lf 811083) (lf 811083)) (lf 3211591))) (node (node (node (lf 1204363) (lf 837764097616855084) (lf 1204363) (lf 1204363)) (node (lf 12819243179) (lf 100063611830326) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353737) (lf 140749837197368) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 7674674281662374150170) (lf 974947) (lf 974947))) (node (node (lf 13758734477) (lf 13691314252) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 1135030265090900044) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 7305739392490930634764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 1153035865627951152) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684845205) (lf 1144039658604183652) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 16107110512) (lf 4228341815) (lf 4228341815)) (node (lf 65428391796839) (lf 1153018271159943182) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490079) (lf 999906875724759108) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 837769590141796404) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 124804502618132) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7010456384819777716246) (lf 1663147) (lf 1663147)) (lf 3342681))) (node (node (node (lf 1105927) (lf 102263507337268) (lf 1105927) (lf 1105927)) (node (lf 1071961176731336846) (lf 1026920778652483638) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1761367) (lf 140752723673156) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1153035864151556122) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 117655797940302) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451407) (lf 999876089399181324) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887647) (lf 855785090444673080) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 778303) (lf 1035922479140732972) (lf 778303) (lf 778303)) (node (lf 499769) (lf 1135026961187274842) (lf 499769) (lf 499769)) (node (lf 9076870067985174806694) (lf 855762000700489742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 8560289163674697580624) (lf 3309873) (lf 3309873))) (node (node (lf 12416524453) (lf 1135009369000722484) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022420479841370138) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 6789194535126662774806) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 1187973) (lf 139646432870407) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 124809468690524) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1153043561404153892) (lf 8121147479) (lf 8121147479))) (node (node (lf 151736094466052) (lf 983045) (lf 151736094466052) (lf 151736094466052)) (node (lf 94905178124557991190806554) (lf 138546787582030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345490649) (lf 7010438366023221690382) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564759124345056) (lf 140749837140024) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8338730055520019054755) (lf 918828890037256236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 1022418279878557708) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)) (node (node (lf 1400971) (lf 14362001460) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947084) (lf 1044959919126413348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974511) (lf 1153022669743390742) (lf 1974511) (lf 1974511)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 1144039658134208564) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 140752723509296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789224625) (lf 999881586957320214) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403045515) (lf 123157785665594) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593222676) (lf 112158239735884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687640) (lf 6789095450437302304780) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007707) (lf 846773493143404592) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1080983766396960858) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 16107962480) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 8560027918612425900046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 999903577189875774) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120682653817520134) (lf 9298140892434703007788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1022439170734014478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1153022669609173012) (lf 1958125) (lf 1958125)) (lf 3457359))) (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (node (lf 16040468647) (lf 15033876534) (lf 16040468647) (lf 16040468647)) (node (lf 1080978823225868432) (lf 1022424880169648188) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 8560117997202043240474) (lf 679987) (lf 679987))) (node (node (lf 1216014781350232070) (lf 1089614) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 100617327796375) (lf 8855473095452583051340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 8191183108030599725068) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345131196) (lf 1153049059767681072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12617728148) (lf 1135039056553410672) (lf 12617728148) (lf 12617728148)) (node (lf 12819325111) (lf 17046683768) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 7674674275065304383502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 936857580318883910) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 963870381587218484) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022420479572934678) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 693636812161368086) (lf 8389533805) (lf 8389533805)) (lf 3490139))) (node (node (node (lf 581639) (lf 1105972) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 9372080996614564446262) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 1022439174492110918) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1153049058291286042) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1835015) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 119854821228622) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054863) (lf 6051198666989325418510) (lf 6376054863) (lf 6376054863)) (node (lf 140203773386943) (lf 7674728341350577111096) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858199) (lf 1144008871808237612) (lf 6375858199) (lf 6375858199)) (node (lf 4765294659) (lf 1035953266674679908) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 7674728318260832927758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 140752387293276) (lf 3473717) (lf 3473717))) (node (node (lf 15637881001) (lf 981896874993221684) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 1022435873004388378) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 792716003963699222) (lf 16980484301) (lf 16980484301)) (lf 3506535))) (node (node (node (lf 1253521) (lf 12214902838) (lf 1253521) (lf 1253521)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 1044959923018727518) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 1153018272770555942) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838921751) (lf 16912449541) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 15034138710) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668568) (lf 7969669057857863204878) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227907) (lf 8191210156016643063868) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 963864884029276204) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 124803965747212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 8560289127390813863950) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375425)) (node (node (lf 26941055131685) (lf 15435874356) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1022420480646676518) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1153024868766679062) (lf 1974385) (lf 1974385)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 139646433427508) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 855785090914435128) (lf 62127843434569) (lf 62127843434569)) (node (lf 8892402629997261095088) (lf 1153049058022850582) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155085) (lf 102262634921989) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1153011673955860492) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 7674701315354766327856) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707979) (lf 1144034161046044762) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198956) (lf 126459138850916) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 7305658328797149446158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 8191246189211708604484) (lf 3195157) (lf 3195157))) (node (node (lf 12282306727) (lf 8855464070661142249516) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 846758099980615700) (lf 1941675) (lf 1941675)) (lf 3260753))) (node (node (node (lf 106501) (lf 1026915279751708677) (lf 106501) (lf 106501)) (node (lf 12819194023) (lf 12214796342) (lf 12819194023) (lf 12819194023)) (node (lf 6107619411) (lf 140754334220348) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7674701303260138422298) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 125353386082382) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1835086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 8191237151226128269324) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 7969840217733447778360) (lf 2089087) (lf 2089087))) (node (node (lf 221199) (lf 1144052852877934716) (lf 221199) (lf 221199)) (node (lf 139650796044470) (lf 9298140915524447191126) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805324288167) (lf 8560117990604973473806) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211559) (lf 1153040265150922822) (lf 3211559) (lf 3211559))) (node (node (lf 3825606697) (lf 1144014369366392884) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1022435872735952918) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 6789140491931134230550) (lf 7315693645) (lf 7315693645)) (lf 3277149))) (node (node (node (lf 1630343) (lf 126452897726516) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 12482887738) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 124808529150032) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 7010591500505180471332) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 101717040758936) (lf 131956428636238) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862875) (lf 8559955861018387841038) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099197104318) (lf 8191246182614638837816) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2617548835) (lf 819749698234925100) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1144039658134372452) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 891790797719519246) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 3959775267) (lf 1080976068271767604) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921925) (lf 140752723329050) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 7010591492808599076886) (lf 7584211047) (lf 7584211047)) (lf 3391851))) (node (node (node (lf 1646745) (lf 1026920779524898870) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 6789041407241773760524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8191246172719034187814) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 17046683653) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227823600260169882) (lf 14362280022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 1153003977508569102) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 1153030368875036732) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 117659287601196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1022398488803180558) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 8191029990041315360788) (lf 909421) (lf 909421)) (lf 3522881)) (node (node (lf 33538124849165) (lf 17046683700) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 124805710577702) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 8560145016600784257046) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 94561490010117) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 9297996782744185028662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 1022435875017654328) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 1153018271965249562) (lf 974965) (lf 974965))) (node (node (lf 11610988683) (lf 1144016568994218042) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 138552156323916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232909905947) (lf 1153018271025725452) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 1035953267681312868) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 131956831289446) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 6789194530728616263694) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 8191291225207982391364) (lf 3326229) (lf 3326229))) (node (node (lf 15503515811) (lf 9371981911925203976236) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1022420479438716948) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 1153049057888632852) (lf 1859787) (lf 1859787)) (lf 3211609))) (node (node (node (lf 1155205) (lf 1144008871808172037) (lf 1155205) (lf 1155205)) (node (lf 855780697633505422) (lf 9298122883533751631926) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698602707) (lf 1022431477776384068) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8560145018799807512602) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248256140) (lf 9060679758) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653868811560468630) (lf 16912449614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1153030365653811212) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 1153024871048380472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 516119) (lf 94563234906156) (lf 516119) (lf 516119)) (node (lf 4228325425) (lf 1144031961552978006) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 8191201123528620867598) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 1153049061244076102) (lf 3440941) (lf 3440941))) (node (node (lf 11879653543) (lf 981886979388424244) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 140752723296278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 6789149499130388987926) (lf 7315497005) (lf 7315497005)) (lf 3375461))) (node (node (node (lf 1187975) (lf 138546787024903) (lf 1187975) (lf 1187975)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 138003205554264) (lf 122610110881943) (lf 122610110881943)) (node (lf 16913440996) (lf 7010609514903689986084) (lf 16913440996) (lf 16913440996))) (node (node (lf 7748434236364146507923) (lf 16107044869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 125352379449422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139653010940122) (lf 6124994650483552600078) (lf 139653010940122) (lf 139653010940122)) (node (lf 141304358904033) (lf 1153035866164822072) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11476967587) (lf 837764096744439852) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1144052852273938552) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 936826793993306126) (lf 66528037642313) (lf 66528037642313)) (lf 3277113)) (node (node (lf 12550774955) (lf 119852807864372) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022424878559035428) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 7969822184643240591382) (lf 7449927759) (lf 7449927759)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 100064618807350) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 1144037463137697850) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 7010591507102250238000) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 981902375571374166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 125358956118106) (lf 8389107771) (lf 8389107771)) (node (lf 1892579) (lf 7231817309306648477710) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 1153043563014766652) (lf 3211529) (lf 3211529))) (node (node (lf 774711505958748292) (lf 126455380754476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 1022418280012775438) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 7674584206371291693076) (lf 892971) (lf 892971)) (lf 3227973)) (node (node (lf 90673421238059478307602444) (lf 1080983764853276724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 1022420481317765168) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 1153029266813255702) (lf 132507191877809) (lf 132507191877809)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 103915460059277) (lf 1035953265466703924) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 124806381666352) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057660081) (lf 1153035863883120662) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 12483354682) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 1135009369001230394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 7231799293808627335180) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 1153022671488221232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 1135024762902249558) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 139652607492186) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 8559982882616152113166) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 1153035866567475262) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 8855401020266358947884) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022431474152505358) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 7231952420594004721684) (lf 811051) (lf 811051)) (lf 3227975))) (node (node (node (lf 1335435) (lf 94567060324396) (lf 1335435) (lf 1335435)) (node (lf 11879669903) (lf 1135007169977630774) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353681) (lf 140752723574840) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 7969822186842263846938) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 981896878013235276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 8486529206778466173004) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 7674674273965792755724) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684845197) (lf 1080990363332509798) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705591) (lf 138554572243056) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 6936804512115580141582) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359011) (lf 140750642446404) (lf 3359011) (lf 3359011))) (node (node (lf 2751782949) (lf 918834384642424884) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1044959918052671508) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 7231817313704694988822) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359067))) (node (node (node (lf 122887) (lf 9060335668) (lf 122887) (lf 122887)) (node (lf 1071961176328683662) (lf 1035927977907241014) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 48934106587159) (lf 1022431477910601798) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 999883785980575770) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 1135024762163740750) (lf 3825639465) (lf 3825639465)) (node (lf 6376087631) (lf 140746884349964) (lf 6376087631) (lf 6376087631)) (node (lf 141304358887615) (lf 8191210153817619808312) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127759) (lf 1080958476085526572) (lf 1812127759) (lf 1812127759)) (node (lf 499761) (lf 1144034160576233562) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 8191210130727875624974) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 1153049061915164752) (lf 3375413) (lf 3375413))) (node (node (lf 15637749925) (lf 1144016568389681204) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1022421579353014298) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 7010555464011580047382) (lf 16980484325) (lf 16980484325)) (lf 3408231))) (node (node (node (lf 1253509) (lf 139647037456436) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 127558583386204) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 1153049058962374692) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 1089656) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559987) (lf 139646433427534) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345490641) (lf 7231799294908138962958) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304291786976) (lf 1153043562746331192) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1351717) (lf 9298077842039919706156) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1022420478901846028) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 1153040261392826382) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 12550758563) (lf 14630469684) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 140752723410980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 7010609507207108591638) (lf 17114718439) (lf 17114718439)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 130304812916909) (lf 1135033558256894004) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 140749300523056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419117745) (lf 140747555438614) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13624270987) (lf 1026922976333217797) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 119311374549144) (lf 7010456379322219577356) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007675) (lf 8191201142220318539824) (lf 1007675) (lf 1007675))) (node (node (lf 3959644179) (lf 119855828107354) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021037) (lf 1835128) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 1153011674090078222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326221) (lf 140750239793214) (lf 3326221) (lf 3326221))) (node (node (lf 10847144912192706764806) (lf 9371927868729675431980) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035945575462789254) (lf 1044959917650018318) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941731) (lf 7010609506107596963860) (lf 1941731) (lf 1941731)) (lf 3490127))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 12819243151) (lf 125356540198966) (lf 12819243151) (lf 12819243151)) (node (lf 1080987069898653840) (lf 124807186972732) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111830139851395718072385586) (lf 1153022670011826202) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174434898054) (lf 1105998) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015642742935) (lf 1035940072535146572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 1153022669072302092) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975676) (lf 7010609525898806263864) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12617728140) (lf 138547525812344) (lf 12617728140) (lf 12617728140)) (node (lf 140200551866551) (lf 139654889193596) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 7969822180245194080270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 8560226107782356140102) (lf 3260709) (lf 3260709))) (node (node (lf 3288670245) (lf 123157516566580) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022424877619511318) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 8191048005539336503318) (lf 7584194637) (lf 7584194637)) (lf 3539291))) (node (node (node (lf 1171591) (lf 117656804573236) (lf 1171591) (lf 1171591)) (node (lf 7583703081) (lf 918836583800078394) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907527) (lf 1044959921408114758) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389599349) (lf 6789194542823244169252) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1835143) (lf 12013707411) (lf 12013707411)) (node (lf 101717040758936) (lf 1135026961187029070) (lf 101717040758936) (lf 101717040758936)) (node (lf 8523604055) (lf 6789068429939049660430) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 882806688208945208) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375858191) (lf 6863008545114027376684) (lf 6375858191) (lf 6375858191)) (node (lf 97322144410151951708749891) (lf 9298194966416557129828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243913) (lf 8191237152325639897102) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522869) (lf 140753058463836) (lf 3522869) (lf 3522869))) (node (node (lf 1400875) (lf 123158993141812) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 124804905271322) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 8191147084731138834454) (lf 16980484269) (lf 16980484269)) (lf 3309929))) (node (node (node (lf 1384593) (lf 12214255623) (lf 1384593) (lf 1384593)) (node (lf 12550856883) (lf 8855401027962940342330) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 140752723886174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 8560118003799113007142) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 16912523388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029098) (lf 125358687682646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668560) (lf 675618015605342222) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260675) (lf 8560145037491505184828) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 1080958476085739564) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 1022439170599796748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 1153043559927758862) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408193)) (node (node (lf 33538393350181) (lf 16107044916) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 1022424878693253158) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 7674701301061115166742) (lf 62129454063665) (lf 62129454063665)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1144052852273938484) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525640) (lf 1022421581366280248) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9445818464107209818288) (lf 6789140494130157486106) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1206988890263601156) (lf 102262634921991) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93696104730989123407855654) (lf 126457528238156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189267) (lf 1153012773467504652) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056379) (lf 855780692398161968) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 1144034161180262490) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 8191102044336818536462) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227925) (lf 8560181070686570725444) (lf 3227925) (lf 3227925))) (node (node (lf 15503532199) (lf 9371972904725949218860) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 1022407285298987028) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 1153024868632461332) (lf 1958115) (lf 1958115)) (lf 3424599))) (node (node (node (lf 172037) (lf 94566926450732) (lf 172037) (lf 172037)) (node (lf 12819193999) (lf 138550679928886) (lf 12819193999) (lf 12819193999)) (node (lf 5839151123) (lf 1022424880303865918) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7969849208440028119066) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 126452897726542) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 15301640270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191321265094732) (lf 1153029266142167052) (lf 191321265094732) (lf 191321265094732)) (node (lf 14093884496544902529118) (lf 846777891189915704) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 516123) (lf 819749693805723692) (lf 516123) (lf 516123)) (node (lf 4228358201) (lf 9371927891819419615318) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 1153022669206519822) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 999907975236386886) (lf 3227943) (lf 3227943))) (node (node (lf 7046832169) (lf 918836583665713204) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 124804636835862) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 6936714444521079078934) (lf 7315693613) (lf 7315693613)) (lf 3342685))) (node (node (node (lf 335879) (lf 131950455947316) (lf 335879) (lf 335879)) (node (lf 16174686381) (lf 1080966172667134010) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 1022439175163199568) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7674674287159932289060) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 15436128358) (lf 14161207443) (lf 14161207443)) (node (lf 101717040758936) (lf 138553498501198) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862871) (lf 1153002877996924942) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 1153030368606601272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3422855203) (lf 9371765739143089799212) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 9372081021903331885156) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 8191246159524894654478) (lf 62129454227529) (lf 62129454227529)) (lf 3473719)) (node (node (lf 3959775243) (lf 112158239719476) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 1022408385884373028) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 7231952421693516349462) (lf 8523751535) (lf 8523751535)) (lf 3457387))) (node (node (node (lf 1646761) (lf 1035927978913873974) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 981886981401952314) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 8190993956846249820172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 8191291208715307974694) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 6493947546356924235790) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 1153035866433257532) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 119858310889516) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834058006599) (lf 1022399588314824718) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 6789095454835348815892) (lf 893027) (lf 893027)) (lf 3547567)) (node (node (lf 90671650296583557193433100) (lf 117655797940276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963875027697860) (lf 1044959919260631078) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419363561) (lf 1153025968278323222) (lf 141303419363561) (lf 141303419363561)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 94561490010119) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 112162400469046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 124806918537272) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 6936804518712649908250) (lf 958547) (lf 958547))) (node (node (lf 13758472331) (lf 112159246368844) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 6936804511016068513804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675216444) (lf 8191246178216592326704) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 1080989263955099748) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 15436021862) (lf 516151) (lf 516151)) (node (lf 9003056068993060733092) (lf 7010555459613533536270) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 8560226106682844512324) (lf 3162391) (lf 3162391))) (node (node (lf 127005875298467) (lf 1135001672419835948) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 1022424877485293588) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 6493947550754970746902) (lf 1859755) (lf 1859755)) (lf 3227993))) (node (node (node (lf 1220741) (lf 1144008872278605868) (lf 1220741) (lf 1220741)) (node (lf 1071961176731369638) (lf 981884782378696758) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698569923) (lf 1022435875822960708) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1153025968546758682) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 138547525812302) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 17046683726) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 7969930265536739541004) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 7305766438277950718008) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 778263) (lf 11543150636) (lf 778263) (lf 778263)) (node (lf 516153) (lf 9372081014206750490710) (lf 516153) (lf 516153)) (node (lf 9076870068535266394278) (lf 8560136005003482988558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 8560262142076933308496) (lf 3457325) (lf 3457325))) (node (node (lf 12416524455) (lf 1026922976333217844) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1022407285701640218) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7305658333195195957270) (lf 16175177957) (lf 16175177957)) (lf 3391845))) (node (node (node (lf 1253511) (lf 138547525812276) (lf 1253511) (lf 1253511)) (node (lf 132503030833297) (lf 119859250413626) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 1022439175700070488) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1144039658134208590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139653010940118) (lf 6493929531958414721038) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304224686305) (lf 8191327247407931654200) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12013838499) (lf 9297996777246626889772) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 1022398488668962828) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642281) (lf 8191291195521168441358) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 11611234443) (lf 126450682937396) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1022425978070679588) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 828744800982728726) (lf 8523735119) (lf 8523735119)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 1135007169977434117) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 8855464078357723643962) (lf 31339638464533) (lf 31339638464533)) (node (lf 189121973370952) (lf 7231790286609372577804) (lf 189121973370952) (lf 189121973370952)) (node (lf 16577650871) (lf 7674674293757002055728) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 1035945571099918422) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 126458467762266) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 7305604285601620901902) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 1153049060572987452) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 131952938975276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1022420479036063758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 738671708923527188) (lf 909411) (lf 909411)) (lf 3260741)) (node (node (lf 103915728511147) (lf 1135026961187029044) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 1022421580829409328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856721) (lf 7674737329858134196246) (lf 132507057856721) (lf 132507057856721)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 103915728511141) (lf 1080989262411497524) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 1044959919931719728) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419314385) (lf 8191327228716233981974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476770955) (lf 963872583899070522) (lf 11476770955) (lf 11476770955)) (node (lf 93091568007182266614972436) (lf 9372080998813587701818) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123159866687688) (lf 8191029985643268849676) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 7010609521500759752752) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 15302656100) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076773038304280644) (lf 1153006176531857422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 8560262132181328658494) (lf 3195149) (lf 3195149))) (node (node (lf 10846928731713944436742) (lf 963864886311043116) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 963880284776317062) (lf 1022435872199081998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 614443) (lf 7674674278363839266836) (lf 614443) (lf 614443)) (lf 3260743))) (node (node (node (lf 1597579) (lf 11543085061) (lf 1597579) (lf 1597579)) (node (lf 12819243175) (lf 117659958689846) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898653896) (lf 140749837393976) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974899) (lf 828747000005984282) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 112158239719431) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8855464088253328293964) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 7969822179145682452492) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664527037) (lf 140749300269104) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684796045) (lf 1080990363466727526) (lf 12684796045) (lf 12684796045)) (node (lf 8523341883) (lf 139654083887216) (lf 8523341883) (lf 8523341883)) (node (lf 65427989127239) (lf 7010591488410552565774) (lf 65427989127239) (lf 65427989127239)) (node (lf 3457315) (lf 1153049061109858372) (lf 3457315) (lf 3457315))) (node (node (lf 3288670247) (lf 100060793061428) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 140752723279892) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 7305604289999667413014) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 188423) (lf 1089588) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1135007169977974838) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 140747823874074) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1835013) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 1144031961552699470) (lf 8120639541) (lf 8120639541)) (node (lf 8523604059) (lf 1153049057351761932) (lf 8523604059) (lf 8523604059)) (node (lf 141304358756543) (lf 8560145035292481929272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375563279) (lf 94566053478444) (lf 6375563279) (lf 6375563279)) (node (lf 466993) (lf 9372081016405773746266) (lf 466993) (lf 466993)) (node (lf 62129454243941) (lf 1153025967741452302) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391797) (lf 1153043564893814872) (lf 3391797) (lf 3391797))) (node (node (lf 12416589993) (lf 112155421147188) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1022424877887946778) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 7305703369191469744150) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 1384581) (lf 837769595309211702) (lf 1384581) (lf 1384581)) (node (lf 3557187603) (lf 12483231802) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 138004279394396) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 983047) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 1144052852273938510) (lf 105016045559979) (lf 105016045559979)) (node (lf 141302345441489) (lf 7305586271203111387150) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304157569248) (lf 1153049060304551992) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 55528894275619) (lf 9371864818334892130348) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 1022424876948422668) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 999877188910809102) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522875)) (node (node (lf 12550758539) (lf 1835060) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 1022413883576811558) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 846759199492243478) (lf 1958119) (lf 1958119)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 1144040757645852724) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 140754334122032) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 8560289131788860375062) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476885643) (lf 1080966172666970117) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 119860458373196) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 6789140486433576091660) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 8560136023695180660784) (lf 2072827) (lf 2072827))) (node (node (lf 6107389979) (lf 1135026961187028999) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 16913268860) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644037) (lf 6789149494732342476814) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162383) (lf 1153043563148984382) (lf 3162383) (lf 3162383))) (node (node (lf 11342766243) (lf 1135030262943416364) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575395639430) (lf 140752723230734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056429) (lf 7231970434992514236436) (lf 2056429) (lf 2056429)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 963864887317676076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583345) (lf 126456051843126) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898621072) (lf 1044959920737026108) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 846761398515499034) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 117656804573262) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 14362001486) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 1153024868095590412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606910140) (lf 7305757431078695960632) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12617678988) (lf 139647037456504) (lf 12617678988) (lf 12617678988)) (node (lf 17114325179) (lf 8855419057754612645974) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 828740402936217614) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861))) (node (node (lf 3825541157) (lf 1080963973643681844) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022425977131155478) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 8559982887014198624278) (lf 7584194605) (lf 7584194605)) (lf 3195229))) (node (node (node (lf 1237127) (lf 119855827861556) (lf 1237127) (lf 1237127)) (node (lf 1369155862660481064) (lf 112162668904506) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 52232641372183) (lf 140752723689542) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 1153018272636338212) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 12416630952) (lf 1144034160575987790) (lf 12416630952) (lf 12416630952)) (node (lf 8523604047) (lf 7010429358823966933006) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106302) (lf 1153029269094957112) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613441822734) (lf 100067101294636) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13356277955) (lf 9371981942711529554020) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 8560172033800502018062) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359031) (lf 1153049062854688862) (lf 3359031) (lf 3359031))) (node (node (lf 3959791659) (lf 1026932871938015284) (lf 3959791659) (lf 3959791659)) (node (lf 981896882577490058) (lf 1022439171539320858) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 1153018271696814102) (lf 15906480301) (lf 15906480301)) (lf 3342697))) (node (node (node (lf 1646737) (lf 12214919222) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 963872582892437562) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 140753059471464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1153022670817132582) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 16912449543) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150619963546) (lf 126458199326806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589619408) (lf 8191029986742780477454) (lf 140752589619408) (lf 140752589619408)) (node (lf 3293443) (lf 1153025970828460092) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 94566053691436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 1044959917515800588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992019110232232) (lf 1153049057485979662) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440961)) (node (node (lf 26941055082509) (lf 983092) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1022425978204897318) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 855766398747000854) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 102266795671606) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884099144) (lf 1022424879901212728) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9445818464106941382832) (lf 7010555466210603302938) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1207006482449645572) (lf 102263642062906) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189211) (lf 6789194529629104635916) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 8560145030894435418160) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 126458870685798) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 15301804132) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229124) (lf 8560036925811680657422) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 1153030369411907652) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 8855473077860397006892) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 1022413882368851988) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 1153030366190682132) (lf 1958091) (lf 1958091)) (lf 3490135))) (node (node (node (lf 303109) (lf 94567060668460) (lf 303109) (lf 303109)) (node (lf 12819161231) (lf 139650191573046) (lf 12819161231) (lf 12819161231)) (node (lf 6107586627) (lf 140752723623998) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 855768597770256410) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 131950321729614) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 16107044942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 191323345494106) (lf 7674737324360576057356) (lf 191323345494106) (lf 191323345494106)) (node (lf 14093884496544902529086) (lf 8191201146618365050936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 778267) (lf 837764092583641132) (lf 778267) (lf 778267)) (node (lf 4228358193) (lf 9371972927815693402198) (lf 4228358193) (lf 4228358193)) (node (lf 131407143297191) (lf 7010609502809062080526) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 8560289158177139441734) (lf 3309863) (lf 3309863))) (node (node (lf 7046897705) (lf 102259816349748) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1022439171270885398) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 738672808435154966) (lf 8389501005) (lf 8389501005)) (lf 3318163))) (node (node (node (lf 598023) (lf 8926462004) (lf 598023) (lf 598023)) (node (lf 16174686377) (lf 102262635085882) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 1044959922079203408) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 828752497564123172) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (node (lf 12416516248) (lf 1035953265466703950) (lf 12416516248) (lf 12416516248)) (node (lf 140202699612375) (lf 5682272792713718054926) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002353) (lf 936849883737489464) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 87650737709102135901454371) (lf 102266124582956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 1135033558257041510) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 8560181040999756775438) (lf 62129454227497) (lf 62129454227497)) (lf 3522871)) (node (node (lf 1417387) (lf 1144026463994478644) (lf 1417387) (lf 1417387)) (node (lf 51132458688581) (lf 1022418281489170468) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 7305739397988488773654) (lf 7584211023) (lf 7584211023)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 1080963975053443126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 837769598262853778) (lf 9298140900131284402234) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 8559928838321111941132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 1153040263003439142) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124085) (lf 139652339056726) (lf 4094124085) (lf 4094124085)) (node (lf 811043) (lf 6789095451536813932558) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 1153040264479834172) (lf 3383707) (lf 3383707))) (node (node (lf 125905424130211) (lf 15033794604) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630151028807) (lf 1022401787338113038) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007725) (lf 6789140490831622602772) (lf 1007725) (lf 1007725)) (lf 3359043)) (node (node (lf 90673421238059478307651620) (lf 1135024762163740724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 140752723427366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192074449) (lf 7674728322658879438870) (lf 132507192074449) (lf 132507192074449)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 94567060111404) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 12214452278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 138001058070584) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 7010591495007622332442) (lf 958515) (lf 958515))) (node (node (lf 11611021453) (lf 13690830853) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091763) (lf 963882478497087564) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357895706) (lf 7010591487311040937996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050138345532) (lf 1153030368069730352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 981886983751221386) (lf 125353386246244) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341879) (lf 138553901154406) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 792711605917188110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 1153035866970128452) (lf 3211543) (lf 3211543))) (node (node (lf 15503646887) (lf 1144008871808794668) (lf 15503646887) (lf 15503646887)) (node (lf 7047028805) (lf 1022425976996937748) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 6789095455934860443670) (lf 2056395) (lf 2056395)) (lf 3277145))) (node (node (node (lf 1351813) (lf 100064484048948) (lf 1351813) (lf 1351813)) (node (lf 1071953479747289230) (lf 9298140897932261146678) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569875) (lf 124807723843652) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8191246166121964421146) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 139647037456462) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1026938369496236110) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451415) (lf 8191291194421656813580) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953183) (lf 7674701319752812838968) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 516111) (lf 981879282806980652) (lf 516111) (lf 516111)) (node (lf 516145) (lf 8486529214475047567450) (lf 516145) (lf 516145)) (node (lf 8781695141208057757862) (lf 1153024868229808142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 999913472794525776) (lf 3244337) (lf 3244337))) (node (node (lf 15637749927) (lf 1080966172666970164) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1022413882771505178) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 8191102048734865047574) (lf 16980517101) (lf 16980517101)) (lf 3424613))) (node (node (node (lf 1384583) (lf 139646432870405) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 15033909306) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631495) (lf 1044959922616074328) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 846766896073637924) (lf 8523817079) (lf 8523817079))) (node (node (lf 151734014066692) (lf 16107044871) (lf 151734014066692) (lf 151734014066692)) (node (lf 94905178124558541550600218) (lf 126451891093582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139652943790294) (lf 6789077437138304417806) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291885296) (lf 1153040264211398712) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476983971) (lf 9371783753541599313964) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 1022399588180606988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807456308923179341512744) (lf 8560226076996030562318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 1400995) (lf 8053702708) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 1022431475628900388) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 8191183113528157863958) (lf 16175194343) (lf 16175194343)) (lf 3441009))) (node (node (node (lf 2885787659) (lf 1135007169977434119) (lf 2885787659) (lf 2885787659)) (node (lf 33538661720085) (lf 1026922977675739194) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549304248486510664) (lf 1153002877862707212) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66527500640313) (lf 828759094633889840) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 1080981567373705302) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 7674539167076483022862) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 1153029269497610302) (lf 3260681) (lf 3260681))) (node (node (lf 1026913085091496068) (lf 11543707692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 1022421578547707918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 7231916391796985692180) (lf 909387) (lf 909387)) (lf 3342661)) (node (node (lf 97318390292621) (lf 1144034160575987764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 1022424879364341808) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057856689) (lf 8191246163922941165590) (lf 132507057856689) (lf 132507057856689)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p28438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c3468a76a15f133c2668ac4a15b16d40b681f6a157014c23750a9868e3b92853c05f003e05fa852c04f00a20aea808c6872021202e7ae87ba8ebb1a1c40546f78dee1d72851c6530b621a6e343869a8ea71fd43a98296a14312cc5f0509f8e961cf63f1873ca13b00ec020841f07fd426e8338802a13300f401f8b9b17b209f4608469d8d0e1a727dcc1fd0b49202e34d8fb910151e2e3f1878aa12f0c847fe5095897e1ad2808d0110eb93ff63438ffd0d35424e1328282a1230a0c3e0c7c10fc61d2a847c1cf05f240fa846c03b007e0954845c1d704351cee3df87f50e75422613182bf0529421e2cc86149eff3dfc3165085868e3b3a841c1a517e941be8378058a10301648378098a0ff178c0f0832b048941f62f086cea0f7177c29e50799eae1daa83bc7e30f8141d62ec852a8dfb1fb437e8058a0b3105c82c8058a0bf016482f816ea0e71efc3fa88028e3b1fe438e47e790021f9c31646ff8dfe0162838c79b0e271fec389506f8e0e1bea836c4b3152141ae2128076a0d30a5c40890678fea1d4a82ac6570fd31fd43f4862c8e8f20043a3479d8fda1e72387c7f90e1d2cce83390551665419e25f84c9159941963c787078ff61c1a831c09f0439418618282fb13792afe25f84c3157d417e39486fa8dff1bfc06f87d90e2d41762408fb380b23ecc3cf5059a0b21bf282dc79d20b31fb43c8472b8fda1caa7afcf5f0691415e0838076a0ab130c562505384aa41462f182408ecf0b7c3b384a2a09f10ec1ab838683bb40e425785a5087e10f40ee904d83b200ba7b3c30b1ecd412e13a82731fdd3fd634885e91fe91d9e3b387750f59412634886730bca1b3a81bc671206d411e0e781d302dd409681286ce8f2b1fd43ca478d8f721e32822c7750ecd1f263f187c89f871a341928fc29017202c3ae86b78d121adc31382daa0873d5c3fe50418be2091c11e503f8d1a0c5c7e14f878d1a0c64087903f05ba161c7c3503f86323d827e3c4f31f8d40f633385d90d6940ee0cf823ea073166c32184aea06f03ac14e503586f614aa819c0b1015940c62b4902f838e0b5a7f8c6951eb20bc47ad827304ea3fc2816cfb300b13d6634a85a303ca079c7ac502b85ea04aa814c695065e1b4a813c5350ad91bde37b8738a04b18ec17650238baa1ad23eac7d50b1140862f086cca03f178c11e501d8d5a18cc254501b8cea1b3280cc6870cd21ae23ffc6950ffe12aa80bc695023a12b425585a30fff191c17946f18de21ffa80ac4110be5404e20f83faa0231bdc3fe869aa01f07842d2500d8d2a078419785e90daa18ec179500b8d2e1b7a804c69503c20cbc2f482ed0c761b52803c1e10616173c051821c8f4b20343d246bb8d121aea802c5dd0d75400e3ff88010ed9400633586b88917034407d4487890e01cc2454fff8d2a0cbc36a4475831e0912237c4750c7211ba7fecfc91ff71a2433385d90d6d3fe60e4856c8a5f13cc2974ff78dae1b3a7fac32f0d9d1f4619886ce8f571bdc3e885888de71bcc3d5442d89860f0c2ee86890c36187435a842d09393fce40087a69fe30f341e5802e9fdf0f241e2802e885b10b43d34fed81220d6406c802e9fd70c342e682189fd316bc40586f70fb63f9e12585f09fcb1f1c4084fe389fa13fc0174fe18cd2132435a47898fc61e227efc5cb0d5d3f763ff88010fb93f6e7ae87da9fb317547ebc6890d6d3f5612585f29fa7171c2d24fd189f219642e285189f9f07841204fcd89f217247cd4fcb8146086a7e4cfb910151f1e3fa87c685a30b442c44fc786f614ba7e2c0a3043d3f0e13482da9f83040407946b58d121ad27dfc10705ad3ef621d84769f771e947dcc80d0ff93ede06480e49f6b01643ad8fb38fb21bfa7d8c2710c92035415a4faf807e06e40ac817e9f5b0a8c1664fab887612aa066c0cf019a19227d4c0f30cfa03d27aac67b1ea93e9e1d4842a9f4b00f408180769f4714d41d684648a6f13ec29b85a49f3b014c7ce4fa19f361694349811e9f3f06ec0dc82189f3b0d541c34f539ea60e341d383a907e93e6e34a81db0b493e460eb8f9080030034000835e88cb01442324f9980a206f403b4f978bd20cca7cac1d70b9e3e4e1e385a488cb0684016838a88bf119422f86489f23179c11f4f8f80a60eb403b4f8d876e181c2b747298ff61ca200cc05100313e2e0dc805102b2068200cc1a1003201da3c0c7f90f013e2620d80769f0f18ac2504f858d1e171432c86aa9f071ff437b875d0fca0b6c2c2862c9f0315d42bd862d05b63dfe3f487f50ec13df603584889eaf20343ae442d8de2203a213c42700de10b2258cf5709613db627886570b6a3db228bc4f90a2d3dee33e86489ef31a4c1e384ae8ee71a242ee83c30d6a189424e46f58dea1dca7bbc10f05c53dd632a85b906121a6a7b7c6891ee91d7e3448f6f0dee1ff47b5875f0de2203c7bac6b90d76186c2b9869a9ed70b7430f8f6a9ee7203c7b8c8010ebd3dbe344875d10160b7431386b89edb05b42854f6b85be15ec34d4f69876615ba7b3c1db05dd1f4e2c4880f05a320043e942cf85a201c41674f658c9a16dc34d4f638ca20b1c3424f618d16043c16f4f5f8ed63d76406880a9eb712bc32382f09eb312bc7abc43d087e00ba7aac4fb0bce067c2a14f5386aa0e3a7a8c6770da915a6035807104bd159e2b380750ad1) (ReplayFast.packedGroup 6 0x451633c8648a27f19542dc913ea1a716dc869514381fa03ca8a0c6790a7944fe18486a0a27b1ed4342513b8c9a2c8a89cc247200d40de1349036a26f01d40388490a26b168c10e513388662bc2898c26905b944be08080f88e9b1d34316512d8a8a14623f5c58b0b261faa895c62f0c6a1b3c2cc82eca25317a40f087eaa24f161c251512580d610c2703c4cf064240123e5c30b0f95358e70381391ac5084e10985a4a24704747f85121878e441a88fc11d1ef144762e6911b86221ac288cc2f9039e0b7a88bc7b50ec144561748332a2270c6487751118946042c0f082f0a21f16c43298698a21b0f1c254510b86a60da2884c6730bca1b32883c5cf01460fea882c5b9060e1a6a881c3210d7144063ba8790a1ff15cc35a50fd8a8a0dcc29d50fb9daa112c6f150f99f921a6a87bc37321eb179c29d50f382ba05ea878c34f070d43be34d904305b943b62f2867307560ee429d50eb8bca19cc2a1853b037e15c2874c1311be9439e0688fa8893b3fcc24e50e586be1dfc02c50e38b8a196435450e1861e0cca3c9c7930fdd433e2e290cea1bf1bc43f850dd81fe03ca86dc64f0a921a0a3e5c1db05e11e5e0e382cc8f1b0f0c21987c50f963fcc3c68797094610340a28450a1b31bec39b8186a1af090412181df034143560f082ec9e0f434c24f4e099c1204ec78350a984ca0b727a7d0a91d513d1e7a38f4e9e1337d42258f08a1a73eec35050d181da1c7437650cf8cb2145a866c08b206542f604580aca103164435450758bd2406a82cc5e90da5411e2db8698a06b1934812c5b7096640047dd8698a03b172c3545001886612cc7fbc3c109393f1609d8cf29f5b07040c14f81839215aa7bbc0d101e53dae1e0849e9eb7134421d84a89ea716c43504f479dca19fc7a3480d869e0e2a400c6e90dd91fee02590588ff300cc84041dd8d2607723b3c68d0ecd12c634984b08aef15dc7c047f58d0e3daa3f9c66d20691fb6349901c8fd71a4481247e580a63d4a3f1c6951eb51dce26187728fc31a347bb47d989e642f23e8c6910fa11f5e27990748fab00dc82347cf81fe3eb23e6c5cf1f8911d60ef84748f871a447fb47bd8d12400216fc68d05bd141e27885068a5713cc2954171806e05c20b9c03702e505be01b816e86bf00e41af436180720d8204ac0330129025e0198096813300cc04c40ed808e03b2070c03501c102ae02280aa831301240c4418b8092062a0c3c049030d038e01a80e286c700e41b1418d8092063206fc03501bd0dfe025837e8703012c1c0437d80960df21c1c04b07051ae634486b88a5b13cc29647b990021ef2381c80d0e050d36406834c8e0320343804793901a1f0a3a7c80d0e9d004e3ec80128efb1f643be472d8fb21cb2385c7d90e151d063ec87408f0f1f643c947858fb21e1a375c7ed0dd51dee3f6877a8e6b1fb439a47158fda1c523bac7ed0f091d5e3ba87568e9b1dd43a647978f721e5a391c7b90e451efe3f187d482af1f8c0ab47b78fc61f823dac7f50fe51d263fa87488f5f1fd43df47698ed21ed23bfc7690efd1e8e3b487ce8ef31da43d147778f6e1f323a1c7b70e851cde3db87368e5f1edc39747318ff61eba393c7fb0ef11ba63fc86e88e4b1fe4398462d8fd618b2381c7e50c5916263eb8588869b1ddc1a641578e4e055a380c72502ad016638180588df71c0402c46f98df60162376c6f900b1004e37680128ddf1bbc00946eb8dd6004a865c8170d791e9e2638327021e0b74315868905be161c31385810d7a203c40087a709454016344900485b71a3416d42e38d1a0b8a16ec68d05b90b8634682e08d331a1c34c46a18d0e1a8234fc6870d3d3d963438f648d7b1a2435e449f8d16127a251c68b09451276345849c89431a2c250450989e21422285c4f10a1542e602990b8a16f013485b4fc1809e3f0283ec69120f940ce0269032a0f713ec83d509d8b824272827c053209d3d9e34a8f66a0a7075c82950218d224082814c5e92051406e348901a9f53013c7d44fb7807a3eda7f5c1db1fd5122e027848a9fbf1a3c7ef4fe18bba3f827d5c6931f553e8e0df8fa29f1b072c7c641a180a206821c5c05307150e3e029838e8713014c1c4438780a60e1a1c6c05307191b4634886d08d9f1a4436746d38d221b4a366c6910d991b5634886d49ea31a447a8417d807e05f2256c693095912ae34984aa85e71a5417944a98d2612a2257c693095d1ab634786ac82c713fc0b1454389f6150a07ac04f01e903de02780f681f7013c07d40f9809e03e2056c04d0159029601d80a481cb00f407240f3809e03ca28cc4f90a31147627c851c8a8313ec2a0453f89f614fa29ec4fb0a7914ee27d853a82f700fc0bd4183807e060a0bfc03f02fd060601f818086d701041b5436980820da21b7c04106dd0db6020836c86e301041b842ed8d2a0bb2177c69505dd0bc634a82f09eeb1a1c7ba451b89f2146a28fc4f90a3d1ac634786b08d5f1a3c35746ab8d1e1aaa354c68f0d5142ee02690baa1631a1c85850a7807e429a846c5c3211940e634990388dd31ba400950c98f22106282cc39520b1431e0998d22811b02342d250c59ade04cc72550c39d760d1c74850c18056008c1e750bf825e04ac04280a4a17b176429650bb816642da85cc355071142de04680aca16b07841958240a1670134028823ea163)) (q (ReplayFast.packedGroup 6 0x1bb2625c1c302fd302e32b850505052ede612834718152e466258c5d08962eda473c2550c211fee20187fa91a317a47a84849817210ba3c2c3110a731964358446b8236045c01744638baa197c7eb4361875a234202bc04700ae33ca169cfb308f90abe3c2879e837b172428b40578096356402b82af1ac9015e7db8cd50092346402b82a71a6a06f40248d19109209f46868faf0a2211ac6b74057837a012c6ac846308ba35941b080571aa20e14287853880af3edc66a804b1ab2118c22e8d650886012468c884900ae14047d78d0d04fa0b4c69a48d1837e409a1c2c34f06d90d860258d5908c611746b28443009234641c283ad074e3e2c6b78d511a1a141402bc00700ae11f41b0877d8efa1e7a231c4631aca012c6ac80491a323e8c29ccd6f009234641698d3508d719fc47344638096356408082aa855f040422e82ab875612320dec0491a32012c6ac8b91171e06f415582af08c60ab41538d47067a34d2231c04b1ab22e3c0de8b910092346429c920701f60aae231846b0c9106f60248d19037a0aac468919b1a6923461a3833d1a46089c6a341bd837606f4406cd23068e34d2232c71301c10abe0248d19009635645c88b8f101a35441578f8b1f46343428e8d6f0a0a2342157c465055a0abc1538fb101e911960398071071611941ab82af23a949de0de81a09f533ea48ea80f29f6f03f47db527582b205ea939c17f1f5e071429e527184e60794176526f8a3e071428b526d8b9e087a283c64f0a0d49ae30285fb0b4949a61e384aca4cf042c89ec43309451ef618f87bd058644f44085265865a3d42931c66b1fad484e90987eea4c3128c37988151fc1434e80084b321a5186687c86b48c2f18642c58616a4bf170420f860e8fe713cc3f9525d8c8e12947ac82f2a4b744147ee8fe6a4b3437c340525789ae1b5292ac3a90719494e40287b70bdd494621d846ca12b19a484a524f8de21a6a926c5530d01492e82288171fad49262688faaa43316d4163816d2431491e18f8fd6a48b151c2e98fe6a487134488652419fae48fe2c082daa47b1a0c91dc7b50fbd07de12581f6a1270b1c84952398cf214ea91bc26d05d93f9e2d78fe6a46b17748e152338bc2406a918d1931fad48be16382650fce1fc4341474da36e098c3a6522d89a61b32915c1c5030548a61d98370a44f175418d91c2a44b0dec7f084c910261e2c204522385860c5c8479079a0f20d22910c24b0691487e0e782daa413175432f855324123f5a906c2472419485690a88128f731ee43ee521da362204290dc5532433142490b86828a0f154c28352178f721fc28acd07722b148563db85f0a4273d7435a52118caa0bfc34d520f9fb61ad2906c1650431482e21d8f78a4133f6c2f7520781aa034c324520583be066c901c5e70479476e08091da87ff02fc07043f787fe16441fb520184e60794178471b87260d2c06f871b06bd47fe2948188a3fb172428c450d8066038c38b870b205a000c04b42d381fe06f415382d287db14341f6836a8a6314c41c451fb8b26168c1fd51f98bfa17dc2d251b3876617048d951f7875a14d41c451f586960d7a8f9c5e50da91d0e37d8743049d465e1af877f0e191226244856e8e6b01d48cb472b80ea1226038848883171cac39a8153031547c677a83411db547be3848096a3db0eb41c651eb8b16165c1fd471b8efe1c6a8f4c07500da10ba0c5c17102de151c15f818aa3cf16ac32a83050d35479633d85e7033e14f215cc3e907e21692158c2b90c760ac28d9c50d06d502be05791b2a3c7035c32451e1817e037a39fc7150e7d477e0ae817ea3bb144c2b851db88ba03d28ecc72d02e1475e29a856ea3ab0aac32451d38a260db28e8c0c101bd473e23383868e331cbc38c51cd8b9216941018518a397143c1b651c9810602bc05646b79eba3d5c35b51c78eda1dac7b88f5d0d6d47163228637056d470e34691c10f7e1d8c40986b6a383188c31491bf9fae46f67b982daa37707040bf51b9838605f28dbc263057e0a0a8dac695231a1a5434791b513860be44a451b58d2a1a3c18182f712b946ce04180a4a3631ed434151af8cae193c4f751ad88662c0a8d5c5731fad46a638187eea34f41cc28351a58c4e0b6a8d1c10305ad46861d08c56970b2ec409c8b84a33f0a8c07c45618df61ddc2b0519d80da01ac16b519b81fe0b528cccb2b0ca227ca3ebc6671ff63f943eb519780e60b52406c3a7101946563338ffb21b6464e3da8810a323054c0b7518f841205f28c6c30705f60c1449b518b808200ec1fc51898c6a0bc28bac26d22e91c7e07087130e3d461e3a48284a30b164c1785183861e44a28b8c31d22e1460613682b4a2ff06c4816517d865e07847fa863b05e545ee326869ca2f3099417b82dca2ef17344be5175865645b28b9c65f0d7145c6075867122d544a61979128a2c70c848b1469f8b6e1a7a8b7c0d101e945b60f082f2a2d70afc8b4c263052d459e0ed830b05d9459635984daa2c7205440386bb0d7215cc30d8698a2c303ac14b515f8b320bca8aec2fb0fe9456e32f9146a2b305942845157877215c28aac16d0cae14228a9c3290f7944ae31386bc8fd744ac3f586aa8fa319dc2f487d0a2a3075c10e514f83ae09028a6c1d70b49452e0b682829fff17a47ff514985861a123abc7570c59451e34c8fc90d71) (ReplayFast.packedGroup 6 0x24408f5377827204f46985373865a48da9b8cfef2096045417841dd8b4e077458585a90b5e16ac58389770f0a2c3a849c2c30d054136328909283bb077482689e683bb4dc40ee8a5f160e16cc5488255200d41369b881dd14be0c2c0ed86950b4e233446484f9209a2c442f085a526e62c3c2db8a910f9a412c0bc87cb022a3fba9b9c6d71f0941369b881dd14be0c2c8268539161d44e608587caa09b15cc9b881dd14be076c1859373161a197c7eb88170dea0b1c2db8305152244e41a441dda6e24e0c1888b0f0b6e2a442d88b0713ce195413282f726f612ec2d388cd11922c34163937716221a442f081dd15f2043c13285790af60b843b087650e921ed437982850946189421984390d061a141d2907083bb028c27c83c703ba0ff42d2811702360d94826538393ce4dc42d3938316224e1458785b71522028c9bfc25522a14dee4f3937f26f645e47ab876b0ec21d2413282f726e2169c9c18b11161a0b1c328828302ca4e1458785b715220d24051824721154e1618886d70d5d4e0e13282f726ed4e0618886aea6ff0c5418b831b14562344588537d9eae0b6a9bdc10b26f6043c57c537ba6e249a454885b70b662c3c5839379862214e29bbc31b237e197c5865375a60e14ea9b9c315063e0bb41368a2a893f130c24f537192ee16e42da8b0f160e4dc436b8b0d1622197c29c82f5061e279c52f8265063646fa9b8c9770b6a2c1c2dc90e3161d46fe2b9857b237d4dbe33d8542a0af071c82b536d8bce14fa9b5c1c10412097a9b4c1c102f54d9e1db860b039215c29b2c7e70ea20a529b1c3b509194c762e586b086fb0ecc98e42af888e0df4157847c86fb111c200837ca6c319e42a0535f82a605c29aec0b321794d6e289817ea6b3170c309535780721dec37e800706bd4d568758566a6a7024404785a4a6a30e6c1ec877d8efa0d7a9a7c305058e428c86f90daa4470be4911534d8f963e6c9a5c119022a3f8a9a4cfdd0be52cd627e84fb0c8618dc2368ac787520e22310c621158e131459a46218996130456742438d2217a436686370b4908ee12185990475162631186210b112d665248f5516b114e62e28538a68f459c2e686350d614d164078f7122614d0e25684af087613729a0c26d21a94cfe21d84d709514cf62d59210a677193430c53398bbe14ea99bc46701e94bde978840125ed4cd607f82a301e511fe816879f08fd4c0e3839302a66719fc13e89eea3c700ac1c340d981b2478a998c3dd265f01ec04b420384061692996c40126014cae0a98186a65300e41cd902ca64f17ac213532580fa41bc982532389c6121a990c1d704314c7e05980aca63b144c2b6477d8efa11f298dc53503414c661d48386a62f041c16a5315820e4bea989c3b306d94c461d6838aa61f05ec0de817ea61b041c985c3b909194c261d68386a60f0d3c1d38368a60b0f6c04b530380fa025a97bc7910f1e1dd438392f726030e541be52ff87560e1a152c0c901e90a7e152829f0c913e3e0e28f8ea5f31c1c39392f8a5fb19dc36852fb83960b5a97cc3df06be4bde0068096a5eb005c00e807684ef057413b52f3802a006c03b52f1872a100420a52ef87be025a976c06b00de1242975c04b06964392044c1cb0ad9021e04380890b4949d622d92e6a3a70ecc8e941b9837249d237fc0350dfd4ba601a83a10dfd4b9e080916e88630ed427384308f070d7c3938782a5cb193434d46b78636073c35b506d8cd60c7c15f8f5f1fad08c657c906d161d089611282310b494b8e05b83e9011202928ebc0c104fa03820fdc07100e6475a0fac1f50af607ea8eec3b323b94b862888faea5bf040422d80f4a5bb054c02490d8a5b700b4014836d00e6039296cc02d02fd4b5e060907181be41c423e52d588c2035407a52d381a23f027bec06f1ef905ce0d2815302e54b4621784290b820ff2878c3a721e14b3e01c839d20594b3632c817ea5974b1c19e8c28a593112c5dc4bfba5922fec1a38c10a5930d0c1a28bf8a58f0d0c19c8c14a58b022c7f152c3809e01448e252c1809a0912953d2a717ae304413f8b98a57f3d7435c511b8b9a18c488d52bd8a962c4a469c4f909f623a4469854911b14aee1168b80a52f13e427d92b5252e2c4c27c92b50a962c5295cc3b509214ad627d92b5252d4ade2a38aaca56b154c2a48b1aa5434a84620839b18ad420e952908317c5464613f9190a56718242b352b18e2e037a957c03f0076087a956c07d01294aae27c84ff23754aa60828490a54f4a9c5cd827917294a9e13d827d17b14a960d881ab17a94a8e01c803717b54a861d1839f1875417e0a9905ea53f464c7fd4aed95da2bca94ec03500722e725fad29d180e069c5fa529d836a06ac5f3528187564a0294dc07300ea0b5a94ccc530bda3012904c5a924114a5e27c84fb16464a5658b854716394a4e54c8a950a922a4a4d6c2c313594a4627c84fb039615b403982d6a51f13e427f8c4aa51b3d5c3a2528b97822ef413e8b9295db13e427d8aef0a922bb2944cc6f18c219fc6125287877215b2942c4f909fe07140bf528389f213f41b6528189f613f422b838aa4ff3dc416d527d875e0daa93dc3af06d949e602c877f06c547562a38b20a337203c7b882dca04f30841a38c069f6730741a38c049f47041c03b81c71f453ec67d7823c9f47070c10d4c5d8e4a))) (q (q (ReplayFast.packedGroup 6 0x244860811ea7db4ddc18e86c727d951b619791fea8d74b4c9bb546982ca0a22a33c43f1ef1519620f9120a76305e49d85463883e51862e0945f878e0feaa2ec8032209516e07f902e9f070c2c9a046878586424c1a48545048e184a2bbc2fb0d0e0c5c13486710aee3e0c34d545989ca441a314c5850c520b6aa2bc0e7030a0aea393c7270f1d39fea1f8e7ea8ab00ec01e81289b8b04c46e2545387461bf2a28c633095d513e2b4916ea2c319c48b0544da08644127dacfb50595512e15f8284a893059412381cd0431511e02880530a8551162d1821aa78f174c9e35421858619941348317284250927ffc67509aa3ffaa21c3051d590f8e1e083e2a88329442088a56a87f0cf474a5065a0ca1052a1ec30b224550ee18e8eac8a5b174c2a586610a5950e6269832f202d48868829003244150de2e4851a98bb09b4196916684d70a5c14d826b009231740c45435823a4922a19c5c70a2d49962a586610d05457e136832d22be4992910c307244150c6087831922f150be18c82da8ddf1cdc377542d84de4ec2a15c1e303be00baa14c35b01260fdaa13d08f222e424aa12c3172261508e18c921ea84304c414b539186220ccc9c8541f887619227c3c7a51eae3e1a93fc0ef090a042291fc349247e1db42bd927ea83b09c4017523f86921dc43b687b71ee248fc2f8541b8cf61502a0cc5d72821413617b904ca82f0db41fb4ca5994a0f64650541580e601c42b854138b5e05b42a9921b0a12189c8485411882217ba83cc2f920f2487aa07c0af025150362b48796a817174c2a593c8a8131794339853ca80f032c07242e38d1a1ea43d687e9208a1614171540587620da2a01c22702c51e361bd878d0fe550061259222a7ff472409653fda5d603642d281e3023d4fee08f80cb025d4fe62f483311ea14fde0c2853c87ab0f542f953f58f6a424a76bc02b023d32a676b83db19513e4e2e08f92a60f4c1c28d4d1f9a3e04e46e553f3816a02929f8c3451bd14cd60689334a7df0d441e753ed9a4e04e46e953eb868637a69f58de9028233829f5c13d027234ea9bbd3771bbe050466f53e9814604ba70ace15026634229f3c1311ba540562eb9014a7cb050466e53e380da01ac16a53c78a9617c2508d3c714220afc52353c785864f1a1f9c55316ad0fae1f583f30b4945b6197916ca7c31edc2f94e8b9d160d0c73f4e279c4e04c46ee521b8b52486a9efcead068a39ea3a7c74f0fdd4f762cb83f4a7b70d441b753d987620db29ebc3b30ae14f5609780b5217d379e69c81391bcd4d061959340a7a70d441b44b3b8a8a059428c4a499676284c15f8a48a48b0414072520380ea12323dcc5a90a8e49143dc91549dbb040407a4ed1833e480a6edc1c904bd2d3e76e8ddb089e3b425a2c54b169d2cee16382c31365110605c825e86b30d6422047ff8ffe168c2564ae5968a2b9425e8b3aa7a308f48198244a79f3f0423b52c180a24b029e6c56f0a3149be9378075076605ec28c53cb8cc2174c2a5852d0f261a0a0fcc5af03f14bde1ee92f6a7933f9c91d9092a78f0b1c4d84f698a323da428f53c58162097a937c51f24de05ea9e1c65f0cd22bca80cc321099a40629e0c31f24c54efe19084c70d714ef619084c70d75127684a8433097e127440751598aa6193c2d4921508c6091c409915904314eee2e18614a4db067c93682bb056600ac9dcc0ff01e94ede9db831b062e28da9dbca6b063e285a9dac1331a7d41d626a9074a76719ac7ae8f571fae160481f53b183be06640b153afa3ca3d541d6904fa09e3e7425753ad8b62194c28453ab8aa6424a8d5c65f0c9a1db43b586f11eba46ac34d53a9a74611ac25584ad087e4e9e1e6802ea74b06740b153a3887a0f2c25453a1878e028c2e783fca12719948494f8988423e229cfc5a90aa641dc3db850707b217ba9ced2150cbe0d049cc539b8b86076c10c53998aa64e5e90e8462a72b4a6c0e58570a42b17542d484630aa64852946c2f702da487c946904ca71f0bdc2d4938f0dee487a9c9c5d50606092c83651778b7e45da9c8c2bf062e3ab29c7c16d039e07da820c5e723ca067c2a29040a71b0bec34d87fd1eae0c6c335903f0b0243e29c5d0f926fb1ff42c0937ca713075c2e185a48aff131c08786bb0d7216042bf86250ecd49b67aa930923c9490e21d9242a377173c93691bb04393c1e1e084b31e0d1fb635785910fd948f691e85f0a6f7464c23150f9a1f23f5a835c42320d54d1e2638afea43f099417e921ea57b154c95e533b8582199434147d38d121f4a975c59f26f51df61ce877ca5970e4c97547bd8cbe1ef20c5c1b70315486632b9218a39b13e48e6478d898a1e327e1c66b1f851ade17c86b6a44b197c99d51c18bba4892244c3b9091115f62be91c0a4c7175493151ff86224d1a8c8c1a52321436e15e92ca89ef06ac8ff44f58cc2436a1a6c4f50699055e27b81568e0313dc3805387876212323c2c5c70f094dae05a936a86fb07141be535b838a4d6a1f6c3b707d914c61d68530854b03f415251dd838a477298dc1bf2635141e2d48506a70b040c07247f38bb61fca8e7c3a9239d472e1d991caa31f07048c7519f81fe467a3ecc6670fb11f0e2f087c280af011402b4385874e0e129c1c3b1250547ce33991f2a4970ea485c4fc3864a492c7e147d389e61f4c7fd537b81b2) (ReplayFast.packedGroup 6 0x486c4c19427211e4a342a2876116321d2428c521b818e27cc17b828d059e0b649c8520d818e0c5c161866504d2543459383110b9a075c9bc89f316320bdc2a9921b241a48fa848c5b522aa05b484855118b821842a87c5c10bc6028c12a81d704360fdc1be9358a42f16d42a49155242e13d2a86c0c7164e50044c1550b85ee27ca80dc4d320361aa4a5e862f0b2e48b280dc4d30b161644916863909510dd626a901a81530efc20885d708161024054837488530ed421453818b9a4e02a3ec67328f9542620f83fb07ee47ac1e2931324bd541e2f1925e8f5b0f1c2e594bc8f53107c30a45858f521eb43f490450b0a0b82a82c4d50cea3e5aa81c40f07f53e5e3668f970da14e36039938c8a33146414155018a96152450354ff8db2438aa3bc5c528ed1bde37b82daa9d71644358538d80d610aa919c5ab21dd405636d901485331994024804710c60b0414c501589aa48ca55bc333047927ae2d69014818f0c9406384630cca3f5c2ee89eb271a53aca7e8ab6a71b031c19286651fae17745595177874a0b4a4f5d38d018e0c943328fd70bba2aea14bc25526b1031e4078f71211e27ac14b94eb0a72031c3278978818f031c14b94eb0d6214e4408880f1ee2423c4f587b512f24eac8bb40c79022419c19282690cca0b0c14a880f1ee2423c4f5829d0f6a1d243259093229224f41d281ab018d53f62df86dd0d5d27ae14b85cd29d627ac32586b0818f0bdc8bc862d050a031c37f507b85ee0a0a4f5c81120ce0c94134866505860a540c287b5051a0b3c14b85cd29d61acc34682d90a721abc358862f20f61b741998c131d5a1fa417b89eaa0f7424c2a286b30dca41ec1618b0709ea2c2214bc297271b0bec9c642979022419c192866504d20a5ca7e533b869e0daa14bc44313e2203c7b888110f6a419c3a483250cca09a41608651243e4cec14b82950d0a0e940d5847d0f421e6c38991e110020a1aa7ec2c3052e03ac57a48e78b86178c4734f958d2613ec2f38f94a5a3177c968429d8092011c14e54dd8a8a5372a7dc3a508f952c6a5889e8a9f3165c1fe54f78ca24ceaa7ac68d039e16bc3df5159a2b227a24c2c18529ba2612926c64f249953b63da8a00a7bb170420f83b907624f7492f480182a653b23d3c3a50df915fe3d38f730afd0dd61ba8800a9e70b0c14b423d83ae178c12a823ca9e3178c11f538d8cca19349c654ef8a961fcaa76c7370e5e062427a817093d719944f682c32292424c14b829524ca1514222818513d653744f154eb85ea0c941348665058628048338297026250948228817027a45caa74c5dd09861af2840c4ab095a18cc84054e78bba132435e54e5820a04a29c6c269064a4e32a71c1d7047d5386a6d810709d5537e2c885970c21537633c85e70a79536e275936309d9536606592448a7f177c29f54d7883e13b2a6ac09d07920feaa69c67908e145a61609168a9a346fc87c514589f6451291cc5e7247114660b28518a97b52f435454c1803a5302a67c0d301f553362e18610a9970b6c82186a0a9930394038817ea98f165c11f54c58c66164425753f78bca19cc9fb546781f6122ca3354c38e920a0a8c5c5c123151a662d58698a98301740724fa5838e3e928c3d187100552c6a588462a28b10ec8a254bf878e4c74a5ec63309511f0e31787c2a1fb073c7e145ef877e17bc87e8408a97716fc32c93749eff481c07d47e19f1608f22c1c5870b063dfc3f042e3864609a408782e28a57152c29550238cbe408aa5cc4fb0ace31ba39dc73b21591f063e08288a96f0c9c90f54b5814e09123ddcf570f7552ce0a08d36a963203c7b8921ea95f178c34985c1087908762cc821c8a2f16f428b54ad8b86086a9d3d3a3274e12a2920cf5d1eae49029e6c19927a14e2e2ee84cf0d6914be2ec852ea4df09948df938b24212d26095812f010a047a56ac17b24de4f32551caa315aa10445a454a9823a1f2aa0ec26f283909c62e6869303ae178c12a914d2166086410e82711f5e472411f4271a2361734349865902f2192413894a8a9570c6c3af533fa67e165ca4254a98b460f2c1e692af005d146632c851889af135c7cb9484a94f1adc39c54a58b7e1b5c3544a7b8b76528a314c319064229ea168cf710c520b42a4fc6d1293e1b52a51c5dd077e470a83cc2c720f1495e2f49256a9433d5c90f52578cea495aa4fc5e10dcd4dd62ef856326ea145aa4ec4db1d6d526e3da92648c5b1a24316538da37e4e327eac5af1fa94afe95f87eea93319ec83d5497823a45d29a1c3c7268552562ea85ab21f128063b08a008c5b15f431687e9208a280640892408afb16142be498f828234fa4a0c94114020c0c4c74941860a0c1c4a054938bc6403aa48c5b9060e43e29c4c5e32711523e3198476a91b1a442f4900e89af19d426b86d0a9171a442f48f94a913172ca43c30f0d5d521626b901aa8573bec69f81491bd54b462b18612887b0f1c7bc9039087a10fca1585a4a31701a4020803b00c64b448c55483875e0dc29cac02300d602924c9c9930a92265a68dc1391a353be675a93951df151d61639474a903076c9b9547f861e4d028d4c68d04d219948d49148a8fb179429d514d8b9a446c8a6547b87620dc2a3cc5c50a3d51de020803f0a3d51d61819412a8e70cbc75649ad858e26b2a38c4111d7d45263329148a8df)) (q (ReplayFast.packedGroup 6 0x62c03c82bd09f616a43278b451642174c330923caaaf099417f828280f313e427d856700f147565f28c2504fa2e9a61bc4f909f601bc036856a96e313ec27e955696b34e440c5c4fb03152d16125898280f301e427c84fb2b09283e23590388317475427c84fb168a2d4a03cd11b0dbe2edc88d86df164e31bc5ac8a0f2b3e4b0c01e80c91fc601e46128be503d25664105833d16e230dc04a82ad0e12062c5fb559f8c6e1674322858d056a47141138219024e086a507c4f909f631bc5f28c25174e09f45074b5989fe13e40c0911b1f5e05fc03a828d09f613f436f838918de30945fb8c4f141e0b1c2948b58ab3b13e427f82072b3707040be5299a5323192120c2ad0481566661895978686309237bc1cf04ca0d1c19e86f72159427e1328657039e05b4856909f050530fe5f08505187d56562cd84f90b1a13f41d7959387f60dba004c00901bd4b1606892c497fb30541a38bfc9cbf09ec13e8e5eab230ed4217558f876e1d72507ca1314161524507558d8b26166430846d189aa1b42ac5c5e3216956261da906b092146c68d88802ab0f16e4972558593e62c844c18b270f722c620cec02d033a0e22aa5d1870d413deea0e8f7aaa5318bc3198ad2a9cf539c2154f359e7e359c2018f34a9d735a409c8e0ca02f1774a754f8f8bca19cca23433780ba018424643358c9a16ac2ea865f1f1e405c19a83372479405e7c7864d0b56175432f8463272e54a44094f8f8b561934aa592e4958300fc7c74a838cd60c7c8444a5594aa405c541943515812b4e027805308ed22de45c88b7005d2b0659384cf15a52a0e80b8b27099a133c5604a55a02e2a0c2678a54a02f29941978a650976405a8a1c0c92285560e2e686b0a96b0614a5a558181fe45baabfc6e527011f4e2ec81cf0b761f4a8c4c5cd061a076c8c486b0aafb12cc823523fa47e144429e557b899603ac6ff5037864640daabcc4d3275153a60998d448fb33fec7f287d8a9971d245004fc784ca1954a6546cd8cda3f1a35ec6670d79129631c84a50d9946f604e83fca023404417045898b1253a23aec4fb09f215b21f1c5b709660f8a30dc1cf06020c6c3ae861b0c3e46f230dcfd70c361d72931c32524c555de2d5869aaaeb187c17055738b66194c25986a0aae3150c29e8355261155be13981e505e537961e295249a6f34dc09c8de4aadb4fac363956b9bd604e469f55699a4a04e46e84fc78bb63f1a896c6a5225a17c224fc3c3093d51c62139470aacf0214017541f8d26507aab2c5eb0dc9558e19384cf0d794df631586250c3a0bec8dfc31b237e53449be869aaac300a407d555f9a6a04e46f1555d8db641f2a13c2fb284d556618b903f21de1d4418c866504d25562aadc5d724b5556609894f29f97173c7e554118bae5042aabc3ad0711555624284dea6ff170c9bf55538b82107caa8c3c707e94fd69fa8802aa9f168c1fa554d898a2d1a926c65f24994dee17d831b21f149369bd924ca53f0c7c94f9092aa97175432f880510061ff43db87b51eba17c4341833b08c5552652f80c7145550462a99410aa8f131caa2c4cd15d154a63db9528847b067c11e553f8cbe54fa24ed39f0939550e32f93beaa7f0bec85187fd1eba54fa7f4c5d51fd1550632f902323264932785cf0b027e359a881c65f220554fe18d86b8aa7b3f2435d42df8216073c19382dea34b1aec35c8581234954ee7038acaa8af515c228553989662a62a93c6db2a4d54de20f84eeaa6b15b430b471f817e1c7aa99c4c3200944ae34485dd077e1efc3b1881322560b6a9e7c6330c5e4f3c23655318baa1aeaa97c5470fe51e36336878caa5b02e4215500189824002a95c5e31f2514ee2a181bf0a7514be02580490a5d54a61a085f0aa4f178491655258b824b72a91c3291431487632f921d20454af62f586dea52b4af494a55218866043c2514b518a96151c5a8551f87560e2a831c5c320c55476045811eaa37133c8025519883e0fdaa8bcd6d02723842a8ac2c70ca21a0aa89c24b13d5543625f9024a9d7197c35a54e78b7e1aa2a6ec61d2125530e1908462a48f19ac923505f834a417a59dc6510e921ed48db8b3b29ed52e619f8ec8a92702d412f544d8b82184c308841f0dc10abe1cb82aea74b530c401536589824092887d3ad20e6443a55bc165107715147e847a9897a434a3a9c5c10f51146605f86fe8533146432687530bd6031c13482d90cca0a3418b82c305f6509c847903f0ea21db43f882950692424c0c281a7074a0a643a18ab7107540fe17d903ea11f513484751a987821efa3a9d3a50a321a5c16c86df05860bec14682cf1d760c4c0f48c23284e0c5c06382690cca23cc47b8b2713e62bdc8f391a9100611143a951a9862e194417b82690d1a19943f391a90e9a4d943f8847b034a200437d53a5a74a1462a13c64d22921fc481fcf710de240fc2bd869aa74b193406382690cca2c9c18b82c305f616ac34d880320ce1ed414a926521260614a6e8b208a33146406391988aff0c9c2bf539189f252e296ec69529253e4e3498f92a5a316f4968518b8cd2539a84ed09d2315451634991448a5f199c297514d8d1e453291fc26f274945562da9154a0371b6480d47e3861e0474178863529d61f8a90dc03725b9146606385191659483603685708a33031c13482c3062e48342df89f305ee) (ReplayFast.packedGroup 6 0x5f45e880bd177a06c437f477989f213f41b747598b62194c7fe44f789f20e12227cb91089e111c2248bae889f311c2278bb281c3013c06880e088bb0eac22e400b80162e7427b8fb717591bb631b86430b3b013c02984728ad7298c537837b14ad13de0058b9d026204e45e38189170112063038566831301345f540e189fe13f401d95668017038460b833d068e30d45ff822700162fb2070cc430b3a03845ff81890ad600d427c84fb1f1a31040da84f7175a1d64816879f0dda30f45848b070a921202376c56b09ee2eb407f92b889ef13dc38991e08b3b310c0708bff031215ac01a84fb1f1a139c6208c3d036a427428c82d30dfe2eb4221833f017a03fc07b82a3186903862ce84f70e2613e427f86ed16ce00ec042918f024a2f6c615827f01c202f405f8fe3009e2eb2376c56b0b3a13dc38386ed012a01ec9ae8b808ddb15ac0f487788b3b2f1c2ce8b670ad613dc38392ad03d21bb45ff8779838e02e412f860d18850626024818920262fb22cecbc7239224c22b5c0350b3a2fb4024856b17fe069c61d877910c21d0c1a281e90dda30ac5b3859b0b1a0fd409280af178e24c60998b8091530f7404c46ed89f213fc0f481ef23722f6a2b5c56b170204fc61a86ed02662eb499a8bc68ad716745f6928f10c22f6c0d2822d186a15ac1468293175a03fc3cb48618722218227bc4f70b3b404c15382a1175a04ec61a44f797da167401a804911521be2008c4f70a5200441c048a989f613f41c88861131a31041cc83891871218627c84fb01124a823bcc4f909f617ac2f6856718811cce233838e8b3b069c0d58bff0b3a3102376c13925750e2e02481ab0df10626024804717da0a9c5d6400b83120e2c0d4804909f213fc2b588a9231e07a45b380330df21bb43838725030e002c04a456b80922f6c951815321b106260c4828d0522450c5d6438b89f213ec1c88c430ad60e4462092a1213a02e430684e7085d0626955873305222eb45ce8bdb04fa054c94e81a900920b0c62188610dda016482f87250ef207a40c48931188214a461c838b0756120461e438b89f613f41c5845d088611fc61e486189f213ec1c887590ad631023acc391213a0e6422e8c388e672e7494e81a9030a01245ed815304fa061c39987250e521d6481382cb0b3a1bb42ac8c408b3b13e427d92b3188515ae0e486090ad509062ca859d048221825bad2c721b630425a2c1bf2b1d2a1e2a4854716452716098813316e920f62f88fdd2aed01e641e831d00f228da4a5cb99068e2e5a41ec079107a28da498c6091295244e27d84ff0376068241ec9f3126220f45db84f909fe2d144898b55150e0c2c0c090a51341244e4898bb700f22924acf8c209227271441e830b250a151432a82f5176e13e415f8bd7122605b488293f516a52fae01e84ff09fa022c065802e968b0b644e2c2bf176e01e41998c1492632edc4988c15107a01e4870494b986e376a498c0791491218627d84ff037e068241ec83d18522edc60889311296218484c8b5890c32edc608893110c22d624a5c079066524c6027805117d520f65db84f9107a007402e90a710ca0394953483d9262446c41e886112960be45ac89c4907b0c0c17b883d16b2257a498cb451262285417b8b59150d2d161828b44a14b0afc0b68bd697d72eac1488bea97e32fc462250a1a1420e941d18c50a143468462f4bf198ae14a45f8509d873e0e9461e502797b605cc5f6501389f613fc93b4c0789f613f41c44b4590c22d125fec4e709212efe5358a3705322caa5dbc079059d2d866378c430a0a2f925acc59d0c8a56123ddd1550f76487a03cd59f00f1266e1dc892280f313e403c911b09f62c645958b21130627cc3309218932b16542c686110c2a2edc4c6c1cb2b1d248e0e4875c915313e427f959a80f32cb4454807905ea263415e8922922713e427d899f132a244c4cd407980f200ecacf8c2f060a2d1617d83070b2a166c322858d138a21949a6894a924713e427d892291534a444c64079915201e24ffd5952505248e58c8b211656244e4ff90a280f32634acf80790b3a16349479291237a0c4c5a2918d185d22a603c86370c8a0cac8ba90a511524d2c846883c915318dc322832b214a45d44c680790b3613e408e934b213a4a3c43089311246244c454816d214127fe86f84f493232efc1a38bc0931b568c5fd92c3132200ec092818b1f662d644c68a15129627fc05184b313ad2636acf90272b462fec03c92c3131a26440928b590076062c9458b6106162c140878a6a96c313e427d8995133626844cf8661269d2d660f491750625264681395a317f616742c6821b0626260c5ac833d06562ff24c6cbfb0b3616742c6803d024e062c7d9821b16c226844c8898d0966404c4b34b619f662edc2cd858d16b20d1c6038b610c0e0fec60083dd153956965d4813916ed568eacf80792b4a568c1a18c210c123092ad3c3b90eb9569603c825506264b0c8ba88f52695568e617860918612d1627c89a1168a28525accbf917ae07bc5b14b45950e2d145ac5027ab3e4aac942902696fb2dec1a18b7c88bb13ec27e845d071556861d79282ab3f13e458c84fb2b332c842a48b2aab0b4d2c17851bd84aa086a5acc2fd17b12d165aa816d1341283e2cd858d2379062e27f84fd141d01e627c8b1916562c9c5ac86df2236)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7e0998cec901719e4a234507a046202c2834b9d861e14e25cac05b00360c440524b93817e1c6a5c8c62f0c6611ca5c3c37b1bfd2dde7e8937902f5249664283dd1bed2466029804f0272241e6ff84031c0523b609f813b19dd23960e783012aea1a6a46ec45b225d235646a8cbd072e32da46ac395074232e2430c03310c1233e16380e2918319f426d846c916301bc036856e8a2747ec8f583f70436144c9ac48ab8c9a2c02441c64d0caa27ba43bc39b07463c522f7c5d70f6e1e2c20885ee90e71ed48338665058253dc14a854527ed08f6198823c90d70efc2eb84088e772c64132833b05b22c640b685450e761d147ab921f276e1eee8f295988e774134595433b8cae0bf40e7873b21220cec3dd4641802a1904825900e90af073c17c942e908f098c16081f290870d1ca5c4835806e45fa414c0151f12441a411c0270792535493d83fc900300e41ed839b21c91e8e18a904883e7195c8a5406996ee352c6a684011a91019e2da8b9280cb39340f98c9680c7098c4554041863e092c7af93c0807f3d7c35d403d8baa17c201dc1e106563b42018c5d51fcd00660238518802b00ec472864d007a005400c886b108e3dd4184816d0582098c9d24019802a239400c88030f6a200446a4019807600f42dc88e50c9a1a6c17a93411729005601e801500762394326865f00ca018c0338069220a200c3fe87b51eba00644589023207a00c42a288010d0500c601f804123ca249448c85bd0a35006600a803b11ca00f4326910510121bd440187b520ce0c1c2dc865f0062208c00c82c3063e424c8a488c11ffa0e940da855f04d61e8c0238058803300fc020887310ee16f428d854500321a0a411c06700ca0b5400a803b11ca00f40f486970d66018c2f5824b0dbe097c00c8e84807b239401d8015007e0104414908d11ba0cd42a28553286e233a01dc03b11da20d401d88ed007a241c414403d91da2e4401d803d170e208a01ec015018e2e7c467403b91da00545d088e500762e745d088e500ce019401d82d702da00fc01e82c70606394201ec30f110500ee42b803d007604bc5d4830f10852ea600a80c7173f2e7c4354ba19722233a46ac64f002a197c46a4b9f8c9e005432f806700ca018c03488b110020c6c35c88110f6a235634184f50a8a23525cec31b251920d65c3883497370ad411382b6972b3dd434d8301108523d602390d0919305b488748c1863e0b0c1a448ab89e2415241fc5b71e0d006616182c7107d005e0f087e2802b23d400c9455021622ac4728883002a4fe443588c904d21b6436d88ed11ba193418b82fb2465005600a84d31191005600b8015023d22ae3e885e900ca005c00a806711ca21ac079811f290a230407588c909a622ac16a84cb0586377a46ad1e511a9200616388468a3b0694400401991ea0cbc5ca886b11ca00640f082ef05e618d413088470ca20bd4161803f00823d9c187882911da441440187490f6a0a0c849816d0a8a1474467401980d201940338063172a17a419781e1002a00645ca886b00ca019c03188e505860b5400b80f3217a4fb2483c30d120d0066824801927a12e568ba8065172a45bc7ff88c8972b0cbc33b826d00ca019c16b82b4972713c43d5873921591cee8aa82fd0e7522c6458807709764fe447a84cf11552e4632c9476970f0c444834b7d864e099417f94d0920f075c2e692ae916312ec9fc88b1117e12ec9fc88b1120d2dee028804d0b46165c12248b19162245626684cf115d22c6029804f097619f423b843b098e133c458490780a6013c25d84c509962454483867d1f792de6997840320c90e9e1d3933a96ef2ddc78d84031e252dde20384051e212dd606389b896e7166c2c683fc96cf0f7c5464b6389f613f456349ff876e2d9a498cc6d177649d45e9448189f213ec24040098e0e1c4c004809685970e64816400b80164e0c165491b89f213fc5fa918f2105218698186f889ef0f4427b477981821bfa3adc4f909f6154c2a5891a89ef0e8420a905b08f90b2e00584f909fa4c4c00595a10595119622582d285970b2c005929b25050ece025804917dd0e164988c488597002c1d9838513fe0b2a1d9c07525050e162cd84f909fe13f40be910706dd0b2e1c290a100160b2c5c68b8716f62de40db867f006e11941d98b7d02462dda232c04b09ee2e0a1d9c47f08860a944e242cb870a4284005859b09f2163427e8133059611941d98bbd04f22f0c093959287670e14005859b09f2163427e83b288cb011460c8c1d18422f045eb81b1024200dc37c8b630e0e4cc2165c3852142002c2cd84f90b1a13f409982cb07670484ac942cb808a2f445e08b91177a06dc01b902d0eb60b2c146813922862ea21c2d0a10016166c27c858d09fe1de41fd910729aa4a0c1c2806100ea05f45b9804502662e6c23283b3172511965ca86310b1a002c3bc94d500823f8c05e859b220e0fec9a581250d622dd4232886097374a9c092928a96e72e345c38b7b16e64ccc5bc4b758df2420c5ba822717f521865b98b9f17362e842018860972b00d401b8b9493ff27fc0054b99961215245834b9798be4b246264b9197962f4433f8bc093ff47244ff4b8198ae100c6264b6789f213ec3058f8092770a9c809493198b2112c5da4861936e2784180893a8767010427c84ff09fa018403a83b3005e) (ReplayFast.packedGroup 6 0xdc282839f24f136d608c802e9a13012c0248dbc99b701240228cda99b301440dd8076990336d46d9827f1ba120d641a83a319b209f46f081391a6520d664080551b6e20d46f081b11b6520d68f08717027234cc41a8d089b6f06bc0db8cd99b7204e46854c81806a0064640827d1bba337c6419331008a41ba640c019006a320466c8db707ba011400486f89b6b09ec13e8db49e4b4fac9bb4e979a4e04ec66f4df58d8e0ba49bb8313035e06dc10390e11a15347669181391b9d33760988dce99333374387813b0d8e347261ccc391a8e04e46fa4c97992e0d0c64c4e93a3221b1c67a4e058bd24ff26b9cf25214a04fc09d8cd69ae33a441a18e849abb35747a283991e5d35761d183951e75334673e833d1d2500461cc80108e1f04e409e8d208a1b3a0c19e8e968827358409c8e0480f700d407193770e221c5c387807b0156143409e8c751ace104c6b5450d98e233b4678841387ba06dc1d1850c815733a409e8d5c80f70114870807b028204e40db80ab1c06104c8164cc99ae6332409e8cd099eb3c7c67a4ccf9ae2333c66451919e4a33d241ec5ab0c9a20f28c5ce85067a3a622c7c58f0b3e0fea8c2d0a30ca6469a861c963082225ba0f1c24703c5390e72181311c09078e1a290c2811b078c046823e830f15bc7c7807682a305440c34f31872a3cc28bfc1391b51453e34880f50d82481a8a5c5530a8e2662893c7d1225d44960228ce6a247008c05240ed817e03b2232c04708c9443e70981391add43860a081391c1d35ce0a081391ae501ee03d8141190f04e46434d71827204fc6b850dd827204fc6f950db82623762165c04b059503de06880f6999f04ec6674e6d88ce03ea734c39b264903ce15680f29ccf39a473381b5034e39b2733ce691cce06ac7414e69835206dc0d98e689cdf39bc0d38e849f8f01ec7e350d984f609fc72942b985720292868c5a5094e4ff285fc4610c7d429e0db9452a14b368c09c8cf89e4b04d4099813119c53c7e0998131026e33ba6e3ccdd0806371a5b3c3df16ce03ac50e4cc59e3e3c9466283d919693c961ed83dd1e493c7e78f8cc107be3d02850cc79080632ea84fc1af0366393a84ec39b000542668f88ea280830b0c0204f61821e1e947ab91271ec142560eb909189f217242d246418c8a1902846c5e722991c1e0e0820704bd11fe1d281b70cfe11fa000c3d9073610543c8878f0ef61c1c00092ee82b7056c0bd40118e4a1e04008460b8172182c1db842a9fdf45d40f083310bd23fba5d0c26505ee19545d04cf599ea04e46ce416182c20682680c1310272340276cc58d0d513986730827d1db13b8677083dd1db141ee027805105613dce7b99530a0e701440df8076a0d710cc4b94e4b9c36390c2f68e4a8e7727cc4c1873b14d541962c9858b2581324601c80370066324214ac66b0529417e6d681391a05416e11a90bb0b49396e32f95149b1b396c756827d1b19415e2458df4a0ab099417b82daa09706d41695027898e40f2809d34524c51f9e18e82630d1610cc07587e70ea245aa19dc26506750b0616086650d09403e35686af0c6a46127fed3e110250f562ea81cf04960c6c17c86b703f2470c3ed83d49fe3179c0f0832b033e45d47f7d3d1011609127f6c07322493f9618d8fd71ee645e27f1d1af162d0d4e1a9836c819f12bc06780e49fbb00cc8164bad85fe2eb224ec3c10baa425424e88129f8f4c141ed91969f8b01440ac8f069f7b0c3c52b4f8b8c560b724e0ca7f138245544ad46bd8bb21af20fcc1cf0baa092ca5381f89853021c0524c11832e1594a4c46ef80921bbc60845338a663e2a37bc65702da1bdc6148beb067e52843a24fa38d1646a27ccd38d09d13e2621284ee988316c47c48c409f1b0c7c8c548338fe63f947f0482186f655ea40dc0cd24891f0601b8035103620cc410865704ca1f0401b80390cae142a7c4d073006e00e4329850a87ff464413f872d0e2e0ffa00ac01525893e0600a934a96b300545ac418b802a062a7bfc0152b113dee00a95789eb300547bd4f53802a507278ac015274d3c4e00a94ae887b005421e4f11802a50f2787c01527a93c1e00a93a89ca300548354e4d802a4dc26fbc01520ad379600a912288d700542354ddb802a3e8a6b6c01524b9352e00a90be9a9300547f64cbd802a412a65cc0151eb132de00a8ff0990b00547f74c6d802a3f8a258c0150961310e00a8f98805f00540174077802a01da494c911120a22f43c68928812302441e74c418ca63d4a61ecf7d086118fe32186390c7e18cc7bf4c3baa7a55da61cc13f1f8924660a0891891cb16e447246f785f21bda61bc2ff1f8d30d62d4941098571994a79486b882221aa614c2fd213d308632a95569833165cab84c178bba558a3c6c5db0f192f0e3278bc2982b0c1cac34c11834a4caa368c6750da12ffe27e8de48153132c0544bfb835a486a5fac5c12a112fbe328941297db19ec9364beb84ca41ea5edc5bd26e92f5e328947483ef16bc0fb4bd3868e50fa5e5c64f27392f1e32f93969787197c9cc4bc18c9e4eaa5dec31f27652eee2cd92ea900300e4965400387b64d5c3848097000600344004bb7854e43725d9cbb31e1e04fc6b64bb3828605046a34baf867a3aea5d6c6f11ee20994908857b05b52ea619885e9229d2e8633491be81ab0aec15980d52771)) (q (ReplayFast.packedGroup 6 0x369a101c487264617ac8e480012322369412f84e71a09080604280a4800716342cd83f48003000c051800081b751f429b90f118d901ee322864301b5000603d8105091a43b41d883b90006048424384e30bd630f46d2800104024a541a891c904061f3c6de4203890e138c1fc42018242138c2e4851b1f6e08240ded1c91a0903de17d89b880f7121c27185eb1b4a0cdc00180010d2201ec1dc918122ae1d7433985e523e61724095854d03ae4244055821880f7121c271807b01ee1b0424386d9037a196c271833700021a4410084fb28fa4bfc013802b005a0d5c3248f450255080624384e3000603dc8e481bd0bd600040f492951b724dac11393f9225e0ffa07bc0030402472407b4201890e138c468903481ef17a4000848709c63d4409580f71e4906f600186910bd606f43628431090e000400184f90d221b1409584e3066e08040bc82031ef6402470c80908403121c000812b09c608020dec48709c6000c2f481bc8a9b02143488511040605e406c8d491e8a1922218d36b03fe50dc7dc909084031724a1b8219280a076c70c41bd8d221b54317820103790fe61528f2486a30a948cb4201a8f63ee48e640038002000c0829407025901ee9fc9034800704bc000c5eb000613ec27c9181000201ec94a812523923a4a03dc5eb000613ec8c0800109c63df403d80a3086101ee105911b0146049481c823125310006001932309f613f4a8f800b09f201ec273929518d62dbc6328c57189a1004000407b800618dc991911b2706166c32184f90b1a18c434885eb1efa1cac2548dd12b220fe41188c6518a630fc550400386a2048c0928487066e0d4427184e70bd6000c50283f70762080403d91810ce647cc055c227183101ee24384e309ce46441a8833700060fdc1d891fb0b9e376c24681010402081c50283c506da47ac8fe862f0daa08b4664854d00f602ac0a08e608a9b20d403d420187ee28141e2836d0b9e47ec348821b0a2a05e464280d90d821f82001c4871b4a138c34885eb000646048ab86730bca47cc2e4820103fa089c60c85a48403121c1a884e30bd6000c8c091f31b4a455c17485c90bca19cc19b86911c32422c288820102f211ac5dd4003890e138c72480032812089c8f94003890e138c1a8830b1b4a3efc724820727f203dc106869103fa17a42d28fb91c3250dc9a9919109ce4a54a8f854d0db242f400182271695000e2f493d121c237d46a78c770006357a724c4871b4a3efc1a8919109c64b9c85e8e489b8b011c6e24fb987624f4a76bc13d1ad5369603a914e86a3121c1a883b9091a138c7dc8101261a082c8e48cf486a33ee40518fb9042e0814108820b090e0d4436c865b226a3b5c27184e71b4944d636c865b09c647cc8e49295226a041c2865135a26a35ca1a8c6910a360ec41b4848d06a2040484886c5232f47246b9519180de01ac2464fb99f720ee48c84fb9890e1b647dc865b0b92138c2738129020a3edc24683b10a36081c6d250a59cce342437e4fb98bd63ee4339918121494646a72848ca3030ee42b7914f80e21232852c4871f72138c3398129020a3edc24683b1037a4a546de4fb98d223ee281ac10724064c5a7dcc81b025139fe6808daa9c334e8c72040f7820203da5e9ce7f17a60cfc7614da59b4a36f42f690a5027a04c470c4eb9841a3ee2741c347193936be09a813b1b5d05860dd816095a307fc10785a495432b442088aa09b7336e475c83451d0512f625e9034a26b1a4407a912f0cee481a892c591226908762c5821c954b154c2a58aa48a6f43b429b421387560e32100c20104250dae1d8836a9daf04048a747e1a3e617a49fc87e094470afc5114e93971a31ac0a38bd08a6f1a44a04947d1f3a14da502c5cf07f5275650289d49cbb4bd4979811e9b2317a411f4d878bd2435a196c32d230108561258947058624d2101c215040535ee2c89444940b17aca808553140933466688347067e3afa13dc27b1b0e364413e8e5c9a8304a4105812a84f7361c13d82791af52d460a181411a812d362d592531ca90fce5a883f31699395632a95769b0f39546c3827f1d61344e0258049008a344a6c2c0251b0939f686783b91a1531f601a8039006631f26e8d30f23be374261ec4e7187939269bb8347193115362a688771e5a0e4c78e4e17827604e46a04dc5809644926bbc1b3035a35da6cecd9d026a37126cece1702763672286c50d067e0d1c7634b4ba1c235ac0a18b4a98f700d401b803318f539060138ed69b7b36f409881371c1d36f66d7813d1c91341678f8e931a0a17b46d24b4b827a37ca4d6c9ad161921de1ca88768a9b15542ad854d1695363e09d8dd89b0b00a408f4c6d8b26553a06dc0db18d934168708d049aff32046bf8d8f1b0936967208131026e380a640d1e11901336e0238cda99f733ec09c8da499af050466b4d179b7a3ac41a28e7c9a1715bc2b381c528f1334e674813f1bd90ffe8708d1719a633c468583ff1a793906720813d1b5134260238d08a1cb47cc2f493f921ad33d67478cf4a14b367409b8dcca0df04c409d813d1c713d161758f07023d3cbe6ef81371b3d320664080e29d1f0d1c9bb4c9999321c3c0a08dcc8ed31da425c400d80721bf438483df25de00348724e89a6a600ba6e8c4ff0c91363e1a08d8e9b7b0d0c1a38e889b730d1c1a18e8e9b6f) (ReplayFast.packedGroup 6 0xd441f4824309d90fa61a880d9037a17ac3958aac84870fa41f890590446090a1a8c00100fa123c0de41ff828204f467941bd837a0ed4000807d01b207fc88485eb0426472421580ab07a246041f783f9036a0d420dec00100fa036488485eb09da1cac24481bd27f20494210435186a204949f843519e3e1f3c400835088434c5c0f141ff9efa02dc27640d98842040406c81fe884310842f5800100fa44240ff9181090e36948c884ed04be40a43e890590446173c7cb822d048618bc1f3943322124a541fc4421800201f40ff8487025213b421090bd29c23a3c05545158caa036a0ffc1ff000201f4247c5eb090e13b41acc3b52a590aae8a5897883ff17ac0ff83b5232210aa107c1d71b2107fe0009127000201f488485eb230200040ff9191217a06f20ffc00100fa44242f5821303fe0404973912f270e4bf41518c7d055a344c8c085370a9907fe000807d221217ac8c0820e81b716ac9a4957681571c3c9f28dcc810b101c6ad407d80fa021409080ab010a041406cc48d26c61452055c07d010a048403e9275010a04141559191217a17ac247848d07620ee40008da5187a17ac5c7841304be07a411388771b8a33140558c791a321fe40d5910e815704e46448b791c01021606d91c90bd6000403e80850772036c93a8691090e0cdc6d29191261a460426984e10eba455c82485e50ce6049405583d10b8e028c12f80d903fe0fd47ce909906b232046bf8d811b2e35dc400435980ae1b0484f955e83ff2a7c87882330a8503662e391dd0a2231b41fa80d921a20d6465e8648815717ac04291810ce6179400090491b4a455c8c8807d01b61a4410086d503fe02ac84846d5810a4c3403e80db00021b2e09281e28d831c5c99486c0810b036c2f580851b4a524c03e848709c249d4107c001171d021604280a301b5021603e80db010a083c287d1910149083e06d807d000249d424384d309c24e045c7869116de1b2c287865b041e049400086c900fa042c25d8691225224c2287c1ff21223ee43f040db80fa2f4436a807d000217ac06d9181209204bc1748bbb230219cc2f284fb0d220fdc28790f11981143e1fb85c70a1e517c9fe40db81b62eee270848681b701f436a80db025e0fdc24384d316de0ba472093d88a2b0ec41fb40db8daa0f4403e92750002171c2438da52322134c27080db025e0fdc1fd87e5076212340838c390d920ba45dd851518f637142f58d5d171e557c209825f03d2443c0db90a70ff21e4485084148dab01f42f58c77090e134c72092ff0daa53fc6608bd1193133061dc9354993301f493a85eb091e1b540978001062236948c88c988dab121c03e8c7709a6390497f85eb24ea000461e86c90d9636948c890bd0daa0ee42b7930d0a86089caaf83471a39326612f8b8e8dab121c03e8c7709a6390493a80010bd6123c61e9191217a1b2c0978091021612ec3488313171e1b5475c4c3d987a01f263bc07d025e0ba461ecb6f17a3464485e4b9f9b9e04ec74c4b6f80022dbc03e4b8fa21e34742f6841296df49d461c49319c0a1b565c7813912611b066a881391bf501f603e848709c21b041528105000212341d886d507ed2ab605a80a304bd1b161528d728d83000403e848709c204a48e48da50bd6028ca4980a10d824b7c08092f507721b12550d0490fa2361a54fd38307d527561fb85cb21c60fec1e2836c8a6f14dc1268347195a3b3c7348e2c8a6f14dc73549c5938a5692492c12b0252028c18941fd8b1653e203ec5eb00fa123c095812d020a0a940fe47e1841250da0fec001091a0ee48e486c50fa21e5c0fe8d7287e74e0489180e487230e44099917e872333fc0988ce883fb557c1a1956c83c7078c6b841bd9c9604c472184310bda384a03ec5eb00fa36945508105091a4644000848f090e134c87683b9076217a409382a505ea1a448d1825f040e08340fe94372702491401190c1037a40cc2d289c517a106f61f98cc5169627541168e552abe201416387c915162a7c554952f155901f6550810526162a8415281050bd6123c0008e4b0fc22e7c8e48b6f006601f46d282ab091a468c1c883b1037a04c411b90a51cce3424384886125de24925cfc0010d892dbe64d8cc70bda33025a5cb4b1c7a04ec6d84b4b826a43a2550c5eb154236945a547b3a6520f643d984b8969704a46a09492954317ac24791911b4a00042f5812923921b141dc81870202146a362c54d0d8a17b48624a05a39204a2247c3b509c23fb424748d18266351a0dece4b1b3a06f409a85ed1e0920d65478a89151a1e3454a47e19e823a9c2f68f4c8f9f33ec099813119c91b568e4851a8d8b431c72546c1a392000428dc51b1a0e04e46d8454d9c9604cc6b04537809231f464d8e9b1d0a386c0d48e688a3704cc0988cf28863337470d43ff9cfe34045cf43579c8a04c47054203827604fc67041bd9b5e38ec0988df2800300042f59323090e139c19b8da52322097c101810500ee0ee415281bd024642f49f88c98837b0a942f5825f037a1b64096900d0625080e243820302021b64991800125ce03e48af83130255080e8c88203217a36947df820306ae4c8c0928f2487f3438476b8cf086af121c00091910bd6369412f8203264604bc36c90e505d20c4a101d3230bd604a48e480012322369412f8203261a33d21a8ce3f027a))) (q (q (ReplayFast.packedGroup 6 0x36f47374ed9827e04d46834ed7827604d46cf4ced99da04cc0988cde8f871f0ca52437f872a0dfc3e7d101082d0e461ff87cf07b20e42765d4510d513ade1c9839d188d3a4e1d183a11e613a3e33e82b682b7056c7e981829b6336c40dc4e8d8cbe48c43424e89888201d4a964e65835e06dc7324e618b26421a6a9c397073a3c5a3c1c34b07261e0c1c049df8cbe19ac4ef4a458c8e11ca511cd0514a9085e10282170b4927d673089f513dd277e3338a44918f231c4658e62810b354c04249a793be269c5114d53880210146a948b19d1a3a2479e839f1e3107ee0fd853511613a361d0839b07463c82744c39d074a3c72741d36b280539fe18f866b20d2491a688c049008a3442734d0d91af209e46c1421da23608720e2c1c502f5398e1d082d293eb0b0c4d4421d83b6173410e91250b4926ae4d582c313e9277e4d389de9cc30afc1638a329cab0afc1638a38858319441604e198c9a4962621c657058e35825f7c2c717dd0ad615d82b52536310a366c6691c310fee20f85c107f510361bd878b0f921034a5a86cc9beb0dec4028df51005393612a85e30ea5147628e87a09c3319ac70c4e4984aa2582723cb01018e28a2722c3c307822932721c5bf0dba1aa23c9c79324c938fe91385f301260ef4a814e3b8dba2c9a71cc227039250222bbc3170aed386632f8a389c27197c3348a6e9c1f193453345778c9a15da706cb29018e28d2705d0171f9245ea2bbc2690aee509a702c5e70336150a2bbc577207e11143a88c2a86ab0d5404846ef8a961984279868d0ca20b1c13295151c064f2c3f8843708723dc43a382e1050607540e986ee9beb1f243ca8df49c071944917487384c621ca6fad4570d99201e37988070d3d37ce32a883e8bdf16b42f7458584ca194434685849be3428c34d85b912f137be2a5883c814f0614053823a9bdb1bc460a4ddb8c9a49648bd4d039a0618526e6c5e304aa4eea6e2c31b23361aea5d7cbaf1ddd07960f2827302c537062c885970c1d36fe6ce90509ab7356c75b83471d1930f683d8c3c9b7b06a40d98e6a8c0b181464041fb875a07ec8394d6d9ada12ba6dbc07300d610ba6d8d09503ae3ec26d7c3af27a536b62c885970c2536ae2df86ae8c4717043114da9a63e009c98c4d5b868a0d0c74046e39ab61b8a6d3c86f01d6230a6cbcd9720de36b40a18da29b3b164c2cc861281a7034c15480fa9b33366409a81311bd93666719813b1b51325e64b83451d05365e09a81311be1364e05a8ad11851321e0ba816298eb321c63a4d459a8a04e46f8437186e20dbc03a92d89b2310cc1e192609b1f3ff4a984427878e109a6c4c06f2419361e32a89f28f7f0e64794407f810201fc3df4d7f816e08026bec6530caa27a26bbc1391a5d35ce2dc89608177027c05d4d718c9e35826b4c6511ac1359e326915a9ac3197c90986829abf193c3414d5d9a0208c2138c2710e1d356e37286ae9a9f0d0c19c92bf0d09186e2d585d50c3535264c082f914d1350e2dc861a9a37077ca9546e18dc2146a689c0b71851342637984a29a0b031c5934bdd8b22165c30a4bcf801636dc4008bdc97172f3c0998b8a82e7002c1ad8be517ee47545b081729a07177c661953496d3002c1ef83d916d13406005835b01462dca67fc65f06360994a768f6299fb17849dd4cfb820e40ba15cc0b7057133d66c28e4101a23a22676cd9f027233da670c5b9039e404266eccdd027604e46a14cdd9bde04fc6764cd799ae04ec0988e3699af36ac09a8dee9993380c09d8f02831f08ec2f1819b031e435a661c3b9076a185a660c00b073e0e4c62649a785860b1c4d34cbf8ca227c265ec5d926f532ce12b825900ed096e12d825d00ed1dce32a89e68c4747ac309442d885a1a743fe87a51eba1dca2ddc5dd0b76073c90f912b208a188c8654225a0ee3db2058c0b1216e0892650cca107f53266659813f193132cea748e3899633504a074ca588b6146a650c3c5282d326609a8d029903088c11785a492bf257c70581391acd31f663e8cfd0272369a63ec1330262339a63dcf1f20be04f466b4c778fc230ec63441ff83fe545a1d8c3b107ed30f67a982b49877062c11848238baa30ea04ec09d1045035632380d496f30e545bc4bd18b6246121eac5ad07a90cb633b832c834b06949af4015809a00525ddc65922592e3e80e94e68a2717242894b7d8caa2df25b7c6552a9510f6349843c9663168c7264ae59b1e3afa556cd690266391a552c1410286350a54fcd1b1b8527566e081391a3121de193887692bf04f40a08cec92ab3d2c09e8e0c92630ccc6b948779ee60b72421c04b008a354a406c311015d1f863188ed88e5718bca4745379b3214dc772470f961a552458846d59086462a360c3ab071117966ff8e0f0a5236fa2a6ce4b0266203229bc27d1cc50ec687183b113aa51ea1f8c3f11e7e330c1ed8f22891f257c14c895480fb2a9403e448995ca122426184bf1585122656584c91661121e7ec8fdb0079108665283dd07be3b2a1f8c3f119660f6465f43f187ba0f7c78d43ef837243cc159425384a6094403b43e99b26362413c8d7c86af0f641ee8ca1067a32c21a8d20f0be5090e2d485af12f106f61ab8137027a36aa06cc3471dcd01f695b8aa88003000403e80d9090e0414a6d4085810a3caa06cc001224e03640de800100fa) (ReplayFast.packedGroup 6 0x1e1b98015000e0ecc273858d0b2a18445f483b5196618dc322810502024aac5cd891302e50ece2738bc486e7005427d84f90ace001c273899b1329005600384fb09fa1b0400a41bf89f613e403e8aa7150e2aaa02cc00b09f213ec0df807d189a31ac1a592f10e4e0d7a00ac59b0b2a0dcc32184a909da016400a800b000e18dc27c858d09f613fc1d992970db6184c03c83b916d20f6405a918f18aa2f7c2828417090a120c23b8cd901c22fc45e48497167d105e55f8afa877301641b9801500160d6c00182410767002c1ad800318ae313463583d908022a221b9c0590b2a163400384e317b106fe00584f909f60f640c48aa715561e44543877b23ea313202ccb71000e0ee43ae81bf034601c42ca84fb09f2159c2c6899b0c2a138c044801507662fe43218637091a11dc7db800b0072252c02c86ff0ef21dfc007899106be03845b44015800e0036006801509da318c1b9845d027a2ed21b9cc630016314c1cd8c49069610041b985eb0db6105c03c87910eea1334996437398a6100463284f909f64a54005834b09f22c8c1bf854915b100562718c68801b13e427d899b0772301404483471839001e00685610db6005400384e50902107c5b18b3500f20dcc3558aed054a113a1b9c59b0c8612a400586ab15da090422783df06e60384aa38b6c86e704a48e484cd1715001e00a800d0ac21b6c03c84e9000e301c03983ad09120dcc25d800b06b6000c2af824116d20f640908bc90eb604c45d8455f80160d6c00184f909f6315c1ec8a9915362a4c54a865f0c9a16c42ec87d706721862244c58d0b2a13a460383ad0c2601bc005835b0006157c24484fb09fa1cca2afd0bd19611226005835b0006070c120838187b22e12120c4f909f64a4a0e1cbb902722e32003c00b06b600342b086db002a13a40e18007077616342ca8613048203f4659418987b21062003c4f909f64acc2a28f1700f20e0412082a50886001c0c4438198060d1c5f28c1a8387002c1ad83810b1a16542b08613002a000c006818b09d212ec36d80790482070c22183210912042c7c080d101c22d245b482f515361d7c527448997063c5c005835b000600e4095812919625674504822712362eac1698bcf07b231421c0c4fb09f200349598545002a002c1ad80030ac213a478b86db00f2070c221800703123144601832107b20d1454d8a930eb22a520c4c00b007211f4169879906421e040c4834b26a20e0460081a70fb1070e0c584de8313002c1ad800309f631143eb83d91529005600685610db601e42f5800b00720d6c2cd864318b20e7400a84e5090218342548c6318ca2d8c59a8c0509122ccc62483451f660cfc0da917b00961bec3fe81c30eee3d7461f8ffb0abd0056005856106b616542c6800309d20054603806f00e60eb4309872903122ed43adc0c9266d1ca63ad90bd171204e45da80d1266d0056274800d0ac21b6c00a8fb70483062c31b864308e6137a00ac00b18920d2c629835b000631641ce800d0ac217ac2ca858d1746090430987290eb600540708b891f8e2daa3adcbcd196204cc5c4424198b2002c5d18c490096314c1ce803909f213ec9598c050e521d6c00a8b8904824a145ea87fa8eb72e8c5e692850ef206b45f0472998b2002c1ce8bb5070a02fc838456189f613e42b3800d00160e7c94b8c5f0ac213946358b63189a1aac1a5844707a21df2355cc6b0b36190c2548c5f0c6e11b46268447151a2ba42598af48ac313ec27c8567073e4a5c005835b000613a462b83d915362a6454b818b066a01e426a8834801b18dc2ca858d09d613bc5e28f89083e108c2b084d50d9e003415286ab138a048c090875b0c223e9411391c52b2e2d92355cba7132906260988139179a06245c4400d8ac213bc0c58bc50b2a13e42c684ff18d200345ac812f0eb618448c786aa801b13bc5e2841f0c6e165436784eb09aa2d8c6a484f90b1a0bd4394861117062e9cace8227210600348cf92891fc62bcc5808ab915321ea4594400d801600e44e2902d001a049438b8b5d23c22d7a2b0c4ef031613ac5b186370c86158426f8fb708e51d6e4ff898d03c51586277818b178a13ac5b186370c86137c22184730ac204ac070812e8ac317ac6a485950b1a1ca43088b832b3a002c01c8c6118de15848bb893b25491ca64ff8994873f13ec27c8567252e31921c5c04f00a6267c37688c3172e13e41c5875b256a247a1c5c6ed133e014c02784f909f623fc48e8927150e2e5a0b9c00b007231bc5fb8173073e1ca41c54b61a7f20b3a2b0d289001600e41ad8c2518de2d84732856097d302e41da8df697cf18f45f381b317d12f960e591a297b3183c5e2d29727212eae005803918be2e3402282d2974f18dc2ca822d0d9d2dfe0e391a296cf13e45bf89e896cb002c5d58b6516ce30b25bfc00b17b214146174a0996fe04cc5e246ab8b1a18c4355800b06b613e46188ba717ca2d84830827f14112fe60058393073631125c1cb8304520eca31ec1a9034e2fe20e1c00b06b618dc321863d09f218c40e18dd09a933adc0054c47a31a3522003c00b0096001c6248c4526a2311a5c1c04b008a2e0a78bc00b07360e746284f0396062aec58f878d15e92f560d681a717a92e665cc8b0c933f018402f875c891f123c4cf4e6f8b7a17048d9927d0c2d38367068a689b7b)) (q (ReplayFast.packedGroup 6 0x10d6125896083ef07dc21a947f143908561638214886b2a34334843506423f6440881f71322076c3f186690d122a3c4e4843300c626565ce8a92932307dc5ce8a8d0cd210d41908fd910261edc4b080311532154c549443583ee2a5c1878dab0dba2a420fbc435149d06be2ea85af05f2073c03d824b223207dc1a485f3035e0e8c430498d8a8a152c8f289d0886b27241908a8d0cd20bdc1328a010f6a1d244508a99011219441639515209a11ec3168285036210d437f496b863a21ca38cc64d0cbe52520a9c3290cd619541318305057e25ac4c6910521461a6c2b98fd71cfe2044074874920ce46dc1428a83035a054c0b8871901bd2636194866b10061ff48338f5d22d604f48a9496b857e0c1432a906d069215cc927876c92cf152c3c6494b8a962d3249fc4cb170d24ee21984c11ec1249e32a8f750612461a491c5b90d35246e26684cf12d5244e4e783d51415234e00a8a6c91970a7c16748c786c228c241ac65110370b1c746480d83ee05945dd44498896112476948019c1e29448128a6e8fff4b9c0ff47fb9dca04f46f141f99b2e050c0fc46218c425514263862081ef0c1407b47e78c7a18523f2c5c309011f861828307127d1f4e869883f021e296a3d9d09b21111ea627880148eaf1d5c8b84799863a0b0c1828263050a1dfc07490708b770c9ca9142fd85fa16ea3c9c4c1098a2aba3c0c1151b691dfe33291688efb131455e47779c8e29723afca4f15320a6450e475d87162c8a22ecf5f08c50e2621d84230cfa4944238838901de11723adc1e10961070e26681c28eb34d740ff4733847218c2394d35d22de07fa393c0090f35000e00191f882b7000c0ad42178006085a376c0031b25181600186048d83000c68d46ab800654aa324c00315a119160018d128c87000c67a463d8006320215cc003057118de0018eb8811b000c04646318006416a2d2c0031851166e001881a87d7000c1f54595800654922c6c0031eb11586001941e8abf000c9fe455180064b72295c00326a513fe001948c89fb000ca4544fb80063e4a27cc0032711021e0018086853f000c14f44b1800649aa24bc003240d12260018fa8819b000c066445f8006117a240c0031f3511ce0018fa088db000c2d244658006192222ecc111ca1113e2dc85b712cd10a67c38a6a883b16f459d441780d602b214bc5e3052d0f9e013802d079612c21dccb3307710f6e09f8dd287af45ec34f8a9887a71a0c82586848593198416485510d050ee659e84c1168d0ece2458c38873f0c7461543858f2619841c240b1800602c21c5ca311a0a29921c2c5d30a550e069bb83f90cfe358c0a0813d19d50dce8f28a6286c30b0c59142af87f202ac2f68b511991090615694e28463146c1168b4a83f3365c09b906f1b45070e2678ac2837f197c341418b8cbe46c20bec17d028632620becc99026e050467c41739caa26aa0b4cd6d0ffd002e273800a81c31b6471d40d585f652aa044c2f719fd01ee17c81f880f318e406a40598c9a32fa01cc3e71b5d005633887e6801b0e5c232400b876a2e3a003c6591cf9000e00188d30006267c027804d0385000e003800b06b6003400a8003076a4aa400a800b06b6283c680800d00060ed45b983d1000e163427f8631007244dc248854502f6041c080807b1f02049435892a7188e2d9a01cc00b226e1244ad38101174a2ee409e8b9318d64a046264015800e005427c84fb1731005600a800d000e4bb489b95a7007210a462b403980160f645484015801a001c27c84fb226e569c5cc8c64801b001c27d84f917320034003800b007213e42c684fb18ca317c1ce8b071196062c57c8015161e08c46ae84b312ee0164169880108861f94626405989f213fc0d1816902fa2f8a00acb0d09f62c2433084f9160e446c4bb921913cd0036005835b09f213ec27e8567001a0f44001841d090227fc4c68b4507122f9c4008c4e801b001c006848118ed0036003800b152200341eb8015187500360038a9109f613e400584fd18b2314c1e98015001a4c441d683610886248c0448bf30c7a231a00ac4fb16122a4427c85670b1a18c488d86b1294a25dc187862900f21f4c52f400d8016001c1ed8b6b0c6e190c0068aeb08e603845e6813323922e22006c007161a2c3c00584f9160e0d7462c8c49055e0f6c5b5864f070a038481c902515f1001e31b8643000e003400a84e100b100564cf8053009e1bb446188d3172d0036003899f0c6e1654321858d001a183c00a84e300b32b4c19b401580160d6c001899f00a63304027805100721bb44618385002a2da41ec891b18a231142328bb0802b014c027899f0dda230c1208b96801b001c005835b00060e2c027804d001a00541c081be802b0134029800b06b6000c4cf8c57171a0f645c0889c800f13e427d8631000e1f8472186d90ace01e400a84e509ce4a5c5b18c6b0b36190c254863708da551a00ac0070fc218c4721801509c605cc94b84fb09f2159c005835b2542000c62b84fb09fa1b0400583d909f613e42b3805882e71f84271800b06b6000c27d84f90c62390c2b3858d0d62314c6318c65037e0f6c5b5880d1712101495a84f909f62b5c56d854b15b10056005835b0006001c3f086d900f213ec27c86311c86159c34b84e909760e7c94b8c5707b22a6445087b3152e2a4c32782c92439) (ReplayFast.packedGroup 6 0xcda148c051009e33cc3eb829129823352148c27d04ef1c7c076415183520a4447a40ff87421bea015d33503c5002607f802b08620024064c0cb270901fe03690bc80133a9c0158dcf1b0202fc0a88c9b01fe0af468e813d1d5210c49ae8ea3019204ec6068c09025e0bd41a4877107ba002406f878f0e2e105420c870b0bae22a404b85af00fd054601591c91a3903fe0158dcf027a3aa468e843103c62e7c0918d81017e4d7475180c9008e054437f40c987420e541cd8ea51d3e3a6c024c45721e100ae015804909d60772024c02b1d4a012422184671d3e3edc6c08035072e012c169804908c211a426e8e1b0192303c07f8e851b7a06dc84f8eab25c2122423280ef0daa0bac13b40ff819203fc5db8e6b03564bec75544dd805601242338e9f088613747db8d8089bb3a941cb92d682a308dc6de4049854a0124751815108ab4d74502415180563a940248ea308aa0a9406480f501fe360407d80571a4604fc74c82ad1b7a054222ac39d072e3a6c74f834f239d05467428035010740b438b88cf20b9012615280c901ea03fc07d802b1d4a0e840248027082e015c6918133027e386c74c82ad1b7a0542024c0c901ea01ac0248e99026a04fc70d90bd1a4501260158ea50742032407a80ff1d0a0a946c0803500e203ec146804f055a39ac6de80490df61bf481687370e121c5c0418d230266386c0a8c6cb1b0200d437e870919364cc475340839b02054401280830116326c70d92ad23ae07a40bd8e4e82a3054401740c981a2386c0998d2301923604011802b1d4a02b403580b31d460e8422a844325ad115607c87d109de1372015c7810f06115474c927525be116c46e8e1b0056008c15681331cd636f46918049239202b497f8c9b01663a7c751839510c20f7475344558f023a643c181011d52050409b8d231c3603448b791db08aa472474f84431d52050469181371c36022c64d81e305d2047c2548ea721764bdc75147838f023a648cf933508b6386c09b8ea88f0304d40a18e1b24ea3aa2382d0bb09f202ba2e7cf47161911262248b4e88e7241c67743879aee37720fec1dd002307f401281db061648041b285cf0f0211cc803903324e21f340ac8179005a379405183d127d23edc072810325b649141fb841f282a01cc00883872282492a008c30b065e00442728f24802307a427584df0886004465a8cc7192a32ec29487828023026438287f91cee3ccc0088f488ff3336c6a987f913aa06a40d58ee68f030c2c0fe9007045e49c21b2c275022a1f2a0fec0a30616076c8dd830b16623f3405181fd025a0d943c049d18b7e154230ac5e31ca232cc30a475787fe0ba46f346718ce21d5a214c429160920fe58289f3060a20fa4bbc9e502a628a24b5cfb70c8604a2466c5b71afa1a823f5c04f0a351e365318a5b14ba1e3452946cf8bd21b3a3f1c24b05551f5e68c829119e51ece075877e8ee7134c720873f89aa0e1a387c54b0a8e29fa371cd0f027236ea1bbc3770a9e1f5a337c65f296e445ca8a4629876a2ff22e3ce191829107602790aa84e3125c07d41f3859e3ab20eec27114be0774587830f13ce1a5420e830312ee07cc2f1825509f24dfc7f58539013e3ebc85b94e283e7077458789e7083a0c0c4bb85cd04e2297c0f9830f0dc64e0220ec9e704e2297c0ee8b0f28fe28ac15f81f3162207843f18af9098e51fc0f087e3061e0b3ca4e41dd83e62c441388a5f03ba1dcc20e8a2b26823fc417a9097161110760f98b1102a6279a0f9c27114be0cbc4f381e10b8e28ac15f831d03e62c3c18787eb0dae0b3c1768b0b0c6a4c745489471156507ce2e38a2b063a18a44f383050ee60afc131827114be0cbc7b3916d12ee18d4491922110062c2c3a481f3161a1074583462993ce0c143b985c7145609c452f81dd023218a4584869b100625ac586462993ce0c143b985c714560c742f4827114be0cbc0f081dd0cde4f440c287b30d35171e1388a5f065e279c466826d26823fc48ba93f91fde51fc8b382f51612042c08e8119022a12ec0cc8b0f12ee2be40178773107e2a445ff8c85161613fc3dc85c7160d109e1ea81ae84e3279c138826505b2077417b842716162c3432882c70c5228043e88b0f2ab228aa314cb0d16221c3c3148bc70a8a152c8f28b08884f09c45008b0f0ee617ac17b826503ba484440187fd10121d247ab86f5084e28ac18b82bf211e44c439f91b6884f09c43e889d1162109c613281dd05ee0c641388b0f0ee648445d690ef10061ff43b687491eae215c21385eb161a0b1c826873f86920a140d6824f0e7e4742213c6e704e30c6417b82710dae2c2c5868651058e109c3b08f570f6a1dac504442784e21b5c58585e906320bdc505826510ae45e44bb810b09fa4534188911d1522109c3198ab3095610443638ee884e30c64505826505b22c444ff880f1ee2215c4bb85cd06224474371862f0c6609c2505caf9021e077417b83190afe45e45888761208a3d5c3da88090ed6484458786d716162c3432882c7141349941a48b09048e092c4b589771456075c1988ed094032c3418c90e3160e4a349c0897693ff546c55949d19eba381c55949c59eae043c18c8f8b1ec1019e17b868d039e092c03349ab8b5e092c406c73d0f6e20324cfc5ad2831266e82b917c9323099417b831b0baa0afc80981311cfd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0348085030e12ec81e88110f6a204c3db87c90cce138c202854b080e10c44199515108910c6029804f2a2a21340188b91223a207a203c54b207a20443da88130f92014402788bd10ba53bc32894f7120a487444082bd1d1e19f4323859c880b22ec49685eb0a42007c02f89ef080a247c1bbc5c506ed1016029804f2a5e1ee44808837172244721bbc65906ed010e456808500d2061c35984050926010c22184de808723a4425864d00d202140c384bb207a20443da87490cce010c1648305058e54540a88f630a9e0b4c00c803705151016202840709a2230a203c407097640f42ec8667086222245be884e8863203c3788c1510620c2c02e804d009e017c16b884f060a0b1cab44407921a1344480440586f6231425d88b90f99061e0348085030e101447c85210db2134c26a892d1256152c4944405810a01a40c384e30976101436386c309a61354474805f0a4201842b788e10c9a174c2a5840700a601340278e0921ba33c42258d56880f23ec457925b078610c4417888703b64b02202c6970dbe061e36d88f8810b01a404281870db623e436e84bb00a6014445a87d70a7e151445d88bd10d219348a991932125061e04288b51f1e22fc03481871176007400d801f004222dc32f84bb00a6014481188110f6a101445e85cb108a54542a285532836150445988690c5e14e417a8b3a880b12ec81188130f6e007c02f88bd113a16b420285450aa62ddc459440580a2013401e8031048e3e4441241879f1e402a042c085030e23621bbd37915a9061e03484bb1f1e061c1bb8545080a1b743eb8563080e23e432685dd1ac20b1c1618840880f24cc44089210bba0b0c6b8440580d212ec0c383770a8a3e3c02d805300a2013402f80610dbe15c429c9379173a0bd412f85e726de150c32e823b21660c540e6840510ca21043fc85dd058600fa202d5150fe21fbc7b88f5d20aa405c44d437780a601449b641879f1e014c028892f0bba061c49686dd16460ddca0d854110f618bc88e8837272627ba1bbcb2300be01842a2857126f22e7441b889706d31adc3ed8030830f3e3c34b86df0fae177c43d880b01d62402042c0690976014c02880850db623643eb853f0bbe15142a1865d11f2177435a88110f6a23a443782c32126187c73f415180ba014c026804f00be0b1c16b8dd91bae100c66f408591c20214029805100be018436f88d902a244749bc862f0ae215020a8c05b00a60134027805f105a097c1258dc71b9102167c788d880d301a47c788d9009a014c03481dd115a017402d805f0db601840c38085100e218448c8d54810b01a40ee88ad00ba016c02f86db00c2061c09e805300a2013402785e5010a101c2008ce8810b014c026804f1bfa101467340698e4201a447888ad0786014c028804d009e0214461841d08f223e440c88e90986193432f901708e6204440781310f6a3fcc34286810946151421c9361067a23641bb886102a239ca042c069115a23e426183c3009a013c7f08433101e3fcc78f84a280d31c84478805d00a6013c0308069083a23e4462843b092223a423b94350cfa2214063886e80d322b40298021009a013c03088f9118a230c7f084c9010a203c2398da71ee21bc44658369114601a41df83d923823d5446c48cba24249a4416810b023a239444248b98216047406a888490c3014402685291a2a100c73a480780a6013479b8d6b08063d0a390c72103b91fe640f824b10a91c8602e805b00be018436e86d909d21234a94911d04be23e43fc84cf0e422384125882c8e43014c02687211d391fe602d805f04be013402788b9104a092c05547d780a601442ef936e8f9b014c026804f18f91e0e2ee8d42810b021479a4781825a53640974771828204f4672474f899e553239bcf2f027a04c471447219a42100c750471f8ac6502237dc34920063d92052c0b701490ff609283fc8da7479c439880287cf014c1f3838e8957134c25684ab0b2e18e491644fd8bd2134c27e933f0d2648b4369862f0c7219dc46584ab1422122c3fd44fd93e21b6c5928b2909a629a447885e927f228d4a008665130213f454d8abb0d9615142a58b1f0ce614f40cd8f7a8d9716b4a8a923b283116ee07b85bb0d8b0bdc4f845f18e9e45c22ddc0f714d1102e2eb83bf0822102a0acd1c902b115f6362812a82b3170c12a94e302b2086226ed0010966201a247c76310264692244c3c3086111862ea85af0496073c35b82f900f61f6c71f443185f6043c4e283190ffa4574abb87650c3a3422213c3c728b2443220acd4d027237e21ccce1719a506ce0d981b70be1019e1cc8b53091e019c50943998d6a16ec409857d29ea251c4c88952866f234471e42cb811a02b2148c06b217909e62ea831b084e3f9a13bd1b70e925172104c39720e103160628d3500ba017c16b40c580a2013c67987d7066e0824062827719a9031613c8c7900660cdc0298d59004203141cc83931ade35448e982911a19031619b8051009e34646798151018a0d0c68381231a7d09e609384148413007c02f82791a1a05ec1658211041234fc1a080088597007c13c8d0d066e014402787d71a3206a467980531ab2015c63c80332982335407687211fba0b2c1c98d6f26b6354220ac3431a7d09e6027827d04f2335469f81230a350cde0278cf300a635642258d650886) (ReplayFast.packedGroup 6 0x4d04514831d03e62c1458082c308262c0c0ee853915f62f0ca7e8afe83e710749a08a29063a0cbc4f282bf03e5107617a830f06162c0c4f289750caa16e420e832b1fe22bf484b8b050cee11ccaae81dc883b0c3c58189e5061625d45148b010caa0cc460a88030e92419c3da909305820e9432a879888274d0451482c3063a27944bb82cf060a51cc582433186622c14221841286630cc420e43358db61f42198c44308262c1419883350886104c58285e10cee3d44aae84d8883b10745148577063a297451480eb08860cbc4cd86db15f1107657f833508d628a42bb8a5c866b193434b8aff083a0cd458287d1085e075c558955b12e911ce0f0843088d7193451482c3063a48844ba832f13ca0b3c1859442870b16ac32694ef06f61f143e383850de21f7cabb8341278d10f6132831b05ee532c5f544318fa210be5818aff0dbe1b9c9fc833109aa2ba4558842f05ea0bec9b98a5c885f175c580841d115655dc41e8805048e1f2476887f315f910762a2854b23ca2bf2203c321083a25d42038f74883b0c8418286551602197c7c1926f14b9104e1908ae92032203c37881dd13ca19541828f75175a1a6c4ba8a5d0b6e002c54744078ffa3d74a8d8ab0832b177c2b2819522810f3e4419576877f0e841d28f2c80231264701400b801600420fec00b03f90e26005896a8703002c30a437780160e220b4c00b02d10d46005864285ab002c659425b8016096a129c00b04a508ee0058828841f002c320420d80163dfa0c3c00b1ef5036e005858c818b002c78a407780163c4a034c00b087901860058f1080bf002c783405d8016394202dc00b1bc9014e005846a80a3002c65c404f801632da026c00b190900be005802e8087002c03b4021a4a64b9200fc5e108d9006e2ea83508017006c005801f009a013c010800b009a013c63d402189ca146a00ec5cb08c1006e005804d009e31ec00d80210016459400d86b300ba0074072812b02524d0c5ca40218016006c359804d009e1b82005c1dd0036007c029804f00860084005846f00a2197c334890080a3007c021802100be017416b805100a6013c005846f009a4ddc00d8321122a1ae44078f711096042c1639179121a047444b40518926008402180690dba017402d805f00c201441878e5c80a3017c02e8061003e016c21582d70b96014c028801d009e1ac429c80e50c5e18d4325857127d20adc2a0841280d3007c00584ea8043010c010801f009a013c062806901b62412034c01f00d210bc20f88c30036107423c88e9115a238432f864d0bba130c2d58d4f244901a600f804d009e01a406dc41d01ab139c0ff40698216006c47d811d122a01a2062c0c5023a110c021810b00361acc31080d5115a006c7f0880f0de2036c00f83c3077e229420f890b23ce213a06dc01b1fc2203c7f9801f081e0174029804d009e017c89e91c112123d5443882d5121a0b0c9bb40d588861acc31089111b2222f2062c01b0cd2042c06280d5030e226445e8c17101e3dc48bc885c81ab110c00d89151171031602e805b00be018472e404380861344461801f09ca010c08e88ad00361acc029804d009e30e4062833302723d54700837b11b101a644380d51209010e00d86b3003e137c270804309ca0174028804d009e017c16b8e8f13ea557a010c0210976042c00d86b300a601340278069023a337419983151eaa036c00d888b122e1af44078f7122f2214206dc04d009e0084042801e80d30084034801f009a013c042c4e529d501a68b2801a80430134027895e8017016c042800a803723e47c7801b003e0174026804f00be018406d806909ca139c2b793f9004101a603480db803e181c306805d00a20134027805f01b608ec363833100430b5401040db80ba18a2010c38111d1006e0ee88f906ee101c02e801d0036013c02f87d1059a008427e88811132217448882bf20ea047c482810f01d6367a010c0210fa2036c43c889120ea23fc2bb8b2281b7101c01084310626007c20787d100be0174166950501b60144026820e81b70bd47c7804f048e083410383cf01b623f442982bf01d6378a06dcf8f00be174c6f780db0c96194c7b4891e886310c420388f0886300843e88f8f00a6013c83a8431000211cc17d8a6310ce221c0758e0106f622b2239c053009e3bcc6f58ef70896230a218c01d0036013c43c889111fe0bec21880eb023e242c0878da08863013402784d328550f3e43c88751082174c28a4021a02a007c218802109a6017439440218862007c20f8691003a006c01083cf023e1d6c028804d065e08ea218c04d0fd510be25988a2810b017403084e10109101e7c79381080e018400f805b0856407432580510c5e017c02e82d7009e18d415b841391b220b447488e1281621ba203d01b29fe3e3c348801f0036008402f8061083e17842df87c3079e11b42b686052b1901a600f805b00c210ba00fc01f00d222b2202d07500010dde1978b7b20ca13fa0c3c31b1131054678284031e010216a94848c80d3013402980c5009e104c09c84031c01010e029804f0c76291200fc1dd0086101400f8b230dba24b200fc405008601a40428187097640f440887b50cce017402f801f117a217416b82c72a2a05440298051009a013c37181390a5234a200fc521003e017c36e8855058e13d41bb891c880b)) (q (ReplayFast.packedGroup 6 0x522487181af08c210364dc8bd714c106be2f586b3061a1b940ac93812912101c4ab893d063606ba203c5eb0d661b94203938112fd101e2e5948908c2299a186c159061a101c4f7840d127a26e418d81d70b961e141889158881b172c23089b8880f05642ea85cb080e299c230897f05ee103458e86671fca042c209c0a3062204b2206cf950afe0cc2203c321035f118c40b86f5101e3dc440987b70e7a0b1c3288bc70a9615145e18159035e47942038a1714c24e4c3c28956880f172c23080c7080e1e1451641af82b2235c5318b13035e1e144bd430d973a0c34206841313d20c3c98e92150c6a1072209c5cb058e104c17a83030d6218d420e8bc3001625e220ec31521a9104e163832108b910364f7800b12fe0cee9c9947f14650c365ce824b061a002c4bf430d8496002c4bc893d0c9e154ca3f82c7178e0c7c4a74159867620443da830d143a056411e8a9b002a2a645e0899482b3056454e841d149d0cee00a8159153a17549238a1d061b0cec1868a4e8677056424c430d847a51fc54d423d802a056454e85d50b56107452789c923ce0c1432a88050ffa1edc7ae9247143a07841959041212e2a520acc9c9153208f40ee86d91536193400a8159151a198c8f382c71006419c3da91712a2a499450e854508e508f611e87d1059d08f60ee8a990fa22874161801502b22a3400085eb143a03ac6f180f903734e34277415983ba056454d81958db241d20acca99002a16ac0ee84d502b2293c17d92e510061ff49fc90671eae508450e41599ffe077200ac195002a2a6c1868195151a06e419884330d16005454d89c902b22a542798a97047a287454c82630ca219c20dcc015153606e454e8335a03607720dcc015153606540fb4015939206545468335143a00544b09171153237b43a84015952e178c0ca8a8d13920cd450e80150372293c3498159152a075c27c8a89077a176c8b8815309961d5454e832f081900564e48335143a19540ca8a8d02b22a542798014866b272432a830502b22a540ca8a8d0cda0cd454e85d9083a293c136832b292e0cc425f861922ce35ca19ac335152d0c360fb8a9c847b1b5c3e841b98aee2a620cac195153a08f454b419593922a5c2f18159152a0c840ca8a1d02a62a6c2df81b913a22a64328929f1ff615142a488111526433c32c80391676184c1818e4883731acc3af419582b22a5422183210cce227c4508a99083a19441638a4f1ff64d04408881705ea1ed437a95150692153c1e94159952e0cec54e841d149e3fc419d8a9d083a293c0f081b9032a2a6433c89c90bbe28741678153153652ec4e8841304aa0c347f5912502b249ca209ca931392054c54d82c712c2060c0b684131cb10cee0dc823da02a07720dcc46b153a06e411e8a930676158c473423d88d62a74339823d13922a6450e84f1151a19440ee9527002b0054198423d837211ac11e8a9c86771b6c0ee41b988d62a744e4896109b206e45498a991fe2124419d8a4e8373158c2de871f28fa06e498344d992c211ac54e8673151a272450e8a99060645c43a886f10e8e30544238a9b29762a4a235ca99151a07dc54d84d912c211ac60a44d9939207dc54d8a8d1742293c2ef87e5077a136413684cd2032203c7f994a90f96499c19844d9939207dc54d81531439126620e8a9c88d71ff47ae901886d317541b4441d85b21acc3af846b09321514239846b09322a642a4854b1526107454b44999532197c3da9515139112462a2854908e7479454a446b9532197c18d88111fae1774544442f8c9e197c18d82f704ca0b1c9469241087a1dac3f7816b069254542ac8742883b0c6c16c86b308d6203c20e842f1535107618d82d90d660bec9be8ffb152a10745ed864b13922a64132865f0c5911ae18d8f7108d62a6c5d689c888d719644e494b7223a2582217c42f1ff62a52217d4bb083b19ec3af4407929e031c4bf433183ba07ce0f98b05080e2bfc2188b03083a0cc44ba441d83e62c142038431085e2c0a0f9c40715fe07cc52e841d0ffa3d7418d8463160110762188b03080e2bfc0f98a5d267a2792203c4311606101c20e8b04880f10c458181f3080e1dda218cb0108620c444ba89e508d607cc52e8319251a0774a7f8afa88d72c144f281f314ba0c6c23589750cbe0b1c94686510cde10f455b8afa88d70c44218c1f314ba10c4581853915f611ac4ba95830b9a192c4f28b01058e11cc582831b0cbe2f0c21e8aff02ca0954990447388622c0c23589750b9a1abc36c81dc88d710c4581846b160a11cc57f86d71b5511ce2188b030a722bec5808bd713c911ae0f98a5d063610c4581853915f607cc52e8b01251a2792218c1f314ba0774218846b12ea10745828783156111ae0f9846b08e61ddc582447383e629742358a290862077417d86910db6405457484f91c9a03ac86080fb1bd511ae2358b05080f101c4f2446b88620cd619a81dc886307cc52e82fb15fe10c4582831b0e322c02218c46b085f1a5c0eb8aff0b5607cc52e82fb160210c49728a2910061ff48338f57085d11ae57f81f314ba25d430d8b0503ba0cc658081f314ba0cc4a008ae9145213549fc442f83e62974a1082f713c9107680a8ae906622c02209c6dd03b907ce58081dd083a104c58181f3268228a418e853915f653f457f8bcb160a1b6489441f3883a) (ReplayFast.packedGroup 6 0x12cc17f8c370d420b8440181130e92308414481b701be1c4439286e90e021494147818c82af27cc132865709e21a2c1aa81570e050d564f9850109261ff454e834185760cee25982ff1199055e54e865d05e21404278868b09260f042d987ab0a46055c15dc2bb1659055e2d9868b09e20f043d585d113e61e9413282f10a8a195c28084b305fe23342508c41100a200c088811320ee1d24285828911ee2c841ae80df0a7a1c440c281570dd10cd6280873b153a0bc42a289f30cae124c4c181af165a05b418484b3227e200c3a491b70f7628da178c2f115390c46260952085e30bc44f984930a020aec59685a90cae12cc34c88050f6e506455e42f193e6195c0ac85b305e22cb425988c9060a1a844029077275a05940ac84b3060a1a843fe8b2713060564259849308520c2c12a939a85e3140424982bb835e004439d42b781c216fc30741918322058a129d42d03323eb411f41af835e094c15b8b2713da4d1c1908b230cbe0b1c328917310221d243da8011173a1a0c4be8b15150e0c0c58d88471fe228c215bc30f080d094e0d7830f04a61b5c894425393da00444be8303061e2c8c163832f26820b3ca1d8a30835f004401ec253007a2e744bc8b1913d24e4ca3f8a2c807b00f40d7825383ba07ae36c9182835f2cac4c18bd713e500f621881eb0c9e00f40d741eb92fe0cec4f7403d898e12742a985a909e2175481195410a0e4874409839d20ee1edc7d1847d0a1200f40d9879f03d620ac96742518ca2193c4f441e783ce0464177422f874e4f5c87a41f394aa29ca0e0c1dd03821b6411793f909a613545338a6914b607cc25e8a52845f070436d86d914ce087e50b8a6914ca1934161831d01ee26e41e786d31006526c531421d888213ba109d3ff07fd070e0f98a6901ee1f4a0e0c21d0382087c0e187d1143603ac2218a7909a613ac884912f14c62964109893e845715242a58a7c843f0cd43e8801114ce0704871821f14ca529432589b90662285c3d48a60843f10344ab421d843a070434b81c3043e295c3e88a19088617a491684d30ce603ac265856b1c223ce424583e6843f2c3410ec69714a6070c0e0821d03ba110c3e885e9245a134c3398a6306f63ce41c6821323da1cd47a3421d899607020e1c1c314ea070454284c108860f4440041c394d20cc40e0864d26c907060ee907514b502ae7e49102813706446434011802251b400881fd002e0c442e6868f0386521cac191ff2312087c05584e301360874097863d1f6e0d545c8409b8b9a0044188937923fe0c54ac1862f231251fc04d81c103fa005c347822b048e18f4117822706aa150c4ef8251252a121a128c5ad02b108ae00891c901360c449bc947f059e17ac7f58faf1f22159c94a8db8815700448c491ff0622560ca3f82cf03fa0d9400b809b0bd6173434793cf06aa120431e8239043a027c7d384e925a602ac9bb83411bd1087e00891ff062a0c44a3f82cf013607040fe8365002e07dc07d862109be54c440987b7043e47246ad82cf048e27ac4d39376843f004400b84df03fa07040fb831126f2076c2e6821f06e2026c2ea91ff062a51fc3668fd710261edc2d68311002e1a3c10e82470be6103caa383f0838307049bc801103fa026c4f98a9d146e2c6459586650aa61b2c55e41c1a8fe0042063d3fb025900460e08011018e026c2f583110d2e070c115919926f24e04ac18b0513e618cc5958b19061a09942138abd058e154c54e85d71df20c649cf84b70e961d8c3d8828505ba1c548e841c38386026a008c0c7013617ac18885cd045607749c093790db227cc5df8b19061a2cac479828d09e2154c16381d71df2004459091e51eaa3624a0a8ac1075a094c10c40118d161bbc3308010845729ac0e0c1dd0db24e02063c0c714ce070404d86b3038717acabf41c1818e27bc0e082f70afe07ca0e0c0c701361acc2f5911d0c6619649c0957f084e2c5c53389ef04ca0704924810b1572133c17b8876838316a40fb81c106422ae417b81c328321edc24741c18baa151494a81c10cd23f944c8810b275e28ca0e0c99123ca28e2063c0c703824e0488e86330cbe026c35985eb2afe109c0ac94c30aa6204c40887b70f6a30d46af82c713b1070604d85d50622173419880c709e216a42a9864f035e550c40990770f6e3e8c28494490079031e04d937914c227a4063831b0ca20b1c5168bc70a8a479494a409b883a077459193792702038404d801702ff236c46f89ed162a10bc532409b83ba07cc18881dd2b06192c20e8b23013628c49c080e126f21b649a3915310221ed48498545101e3fcc1b0875d02fe2c5427a8b1a82ff0c44ac1863503b60bc4085841d02fe42341de825082ff0c44ac186350016076c178908d06aa48e204dc3112b0618d431793790b9a1a3c0eb947f082605fc04d81c1023e3614068822b04323ebc15b422b8c6a18bc115846b057508ae11590c10dd9094689984a283830c449bc958303820944095446ba18218f2128c1d70c6a18bc18885cd1f6e11ac1288f9f04320ade62582b688d7075c31a862f0b9a4b348d18b9b0431070631a862f033250b40ba812b23463edc15b417f83ae454410f81c102fe36140964413a6f20c4405184131b0a46ea20ec311080f53f40ee430daa1629aa066c0cd01c906be0ac830d080e17ac35986e50b96))) (q (q (ReplayFast.packedGroup 6 0x20c023813b01d6398c76040839bba320c0418dd483430cb421381a128fa10345728429067e374a214c13b1d86327c7608ebd00660f74006844b151a06b41fb91dd1ca5109e9388e05024615bc20e8a31081a2b947498413084e0c746e94427827600646c1441d881a2b942f684139d8e04ec6f0440d9b8604ec73d4339a7be0ce419f8e78880f3ffc1f8832f22ea45b4a6784019dae4f9c70f43f1859e467413683f1217a45b21f8c6db07e240c45b086c3065e3f3a1f8cc5d059d0f6e74b813907b504de09b8cf7028238a209bc133026e34c2149ca61052652c21f6d22b1f5a18421f3c5450e1e0dca1f2c00109d50f86179812505d90a7e14f9316879342ec2a843379db20cda1dfc2cf1dc501e602f802503be4f340cc85971eb601e425443ad823a01421d5c5cb078e53f4a3186dd024a3b2a1cbc5eb1b6d09f663f827d19250e4e3068706871b179c81d427f9cbe395c13f8eb487070ab491b4381896605621b8c79306610d96259833086c30c1436f800486bf450c097435d9c1a2cb200fc691003d0b7e2df94fd290e26d487182df139d0d56008893913a60d5418789b5280226943e889d7131a0da21aac9d31f0a273c2a980e3002224e400282f9136a51fc89489a513ae17549e442df85ea27bc32f831b06aa272c4e385dd1fae203c7b8801103ee24e416f924886ab004449c85b5039e271c1e19234869b33140ac41498292374a1a0d4071e1d05460a88d468677096ca6643258642458c37981591fee16dc30e8625228d0c261898c4700090bf62a193090a790bc667e84de85270c9c5304251a452520c30b41d9898a12220d4c0e7089106261cd8188834f0c94809415f8b26057a076c397077d026e0ec809a81c709447f140578cda37d202ac68d1c0500ae7348d8c800b01540248ef7000a37ac0158d95017e30cc83880df07420e741d2839705e21c4477a8ef11dfa3bcc1f6871d0a6203b414680e31ce20a4c77786312ad501560248ef7000a37ac0158d95017e011c221844b1de6037c38b8055259e015a02ac0051bd60154ab54049800a37ac0158d95008e55ac09d8eef045a00240d38519000a37ac0988e3103523bd409e8efb072a0e6c77980491de1069e0d382fc80ab04ec02a8eee835300149ae956a80ab08b411b80550011020e1ee909d25f21e3c126841880af43c4778402b800a37ac01580051bd6032c09d956b1dde08b40048347270a3aea015c1311c6100160028efb131e050c09b8eef1c6208b40154055834e39c2002c005067606a4779800506823bdc184805721e236a48e482a51de23bd4657808300aa427202bc1a91de60d0477b8309000a015c1528082868306a477983ab000a478c96f41a9868249d471881a91d7604cc09a8d3f1dde08b41a3800883530d0493a8e31000a06a21a0c005054a3bdc1cb804b000a020c19dd5811c6206a609a919f1ddd020e6ca8ef7006a3aec1a38e9101063aec0d48e71044e2eba19ac72708f9001619a8fb708b6119c7798ebb1b2a3bdc1cb844300090cd619d83411c624cd4777813f06690d0619d91c927690cee7db812e866b472469f430987420bc48e78ef485fb08dc73842f1872e0e74779834f1de10b161a5839306bd08162f591e882bf166410285a4803306d400c40e3869e14c41f6931b0a6a057c925846c800b00d423e90710f361e7c0028713205a0b1407141499d8a052469342e1826a04fc67b40ab8156305215fc01316310a6e32f8651058e09947f2877905090a3e294829a84ef13547d541d58746429c864418d991204e463c416b8ca20c6c1638bc682cf0c6c0e782f914f5055e19382fc82270c14a8a90df1ec904469ee9555070102562f18f5524be3fe43a940138a02124c15d801314d627cc17f85b104ca195c0879112802727cc0098095022228dc24981af165a260c184816d0cae09da088c493035e030459381110a8e3fc45904111965a260c184816d0cae14049d687af100637c2060c59517fe07848ba85e306560f2408a93cd005d02560fe801382b2004c53589f3066a025413686570efa124c0d78b2d227220fa04ac159002629ac17889f3146e098c24981af165a12cc2d983c111ee195c18282bf16de55cc40288030ffa1e243a487a50506302c060816b07c20e8c37f4013953a004c3fe89f30a020cec0c6401385e2004c28289f302ce140c01b833503d214043d28a9d078223dc0ab818d09660bfc19d8df31fee20140888113086e02520abc8f713e60bc419a8013153a3d5c28281670a0600dc13281e90cae1404278868b051e055c38184370872126c24a818d0782099417f833b05c220140ea80958f121bac1f287090129055e47b83c10f4a124c31282bb09660cec25088050222044c3c483e107ca0e8c0ab92ac851f23dc4f982f1066a004c54e83c10f4a14140b38503006e09940f486570a0213c4345849308660aec38184b3067611342508805069a044408987890dd60f9438492ac82af1c243ba86eb069a1004293838280272a741aa87a502ae074c0ea85870af627cc13286570a0223dc479818d09660bfc19d8805100641dc3a4850b05120d7400980c181860304250401380264ac20c6c4930575055e4f98501092605640ab87fd0681055e0ab81590b660f0447988f7087210dc4f9826505e2195c28084f10d16124c7ab87ab0576) (ReplayFast.packedGroup 6 0x37c2319215102e28b437a853905ea0d241638b9d134507ce06f802105320c6c0e781f30baa092c2319215102628b4112853883e7008414c80df0dba28c206fc1f328fe08f432f86dd064209dc7fd82c7060619444098811101e1f243a487b51ee214bca8a82c9296e1514115854f111e3f4437c81650e260a0c145826701bd07cea3f823d0dba09dc04183210cbe298c8f285452a2a1fbc7ae9173277e07ca13bc083137d09a61638d68847b08f429c830f047a14e42d7824b0baa197c1908463090e204c2a2854b044a073c1b9423d8b5e092c2ea865f004251fc11e801d058e0c0c328923d08ba0c6c1f3401d937a0074489423d84960c8490a42258b5e0bd44064219a2de07ee152812883973d7c35c41c3898e0c920d4c74f159a131c573419b97ba39842df801e832f1b7c01086e6831f073c1e18689243e0b44822880f0b11001e00384d307c905d61ad8224818b191c13780d70189046e75884031d5d035608d80d509a250d47ad84d721760ccc5d9411b81aa134421d802109ce3d6c92493a303f6034406290bb032e1834a1a8333031d035626880d509d24b4c7d540d581aa05d408d80210dbe005c199411ba67e046a0bac0d5202a046ea1a833281ab001c26884e9090a035498b879703964f8c08d8f5b24ae36b485b8a311646288c6a2411b800e3d6c6d6831d146103562689257286a2efc19089f500fb374c09e8ec4800f134492185eb03524924a1a8f5b00be046c2c885a30b2e035427484ed090612147dc8021257a00441999407059e001c8668f0f0d4611d49e88fc503363da468583f926ee0e640e1807c800f06a42689243249250d406a84e909da121401092bd280e0ccc00885eb000e14e46a587811b124724157400789a2035427492491eb6490ca1a805f09da120c01092bd059e0ccc7dc86a3024a481419985eb1a16001c2868cd100fa0d5c5e940bb843202ec0ba804281ab3d6c85d84d103524e8c06a81fa843f0c7c1618e8c83f7134421d94d308de2b1c27441c38822269a0d4c5eb032f1344921924925a63e647bb4171a5a613aa070c021164d020e01086df01c2197c18d82d913da0bdc32882c704ca490421e817f0fde059441d951480af19f42b0402180ae020c36d86d902e2087c0b880570db61b640cb8a31146a16ac18c864d05f61a6c3fe8f57004245e44d4402183520cc4269810b04ee000401089a88353076450f419782e2020c36d86d9032e1b140cb8b25062e0b0c27e89f10662043c89887610f6a21cc58f805924c9065e18b82690cca0b0c32682fb0aee509c81f87510eda1fc4615829d0692424c0da83a505a604c491988da82e3015c04186db0db22c8c5198a67165205c418e82690b56065c26a81fb1f56042c44190ee832f1b6c36c8b290106299c59185e9032e19cc55c81d90662134c9d182fd0336061a0cbcb1d0db61b6402b8a3315e603ac594808314ce2c8c55c81d909960dec19884d327460e3c0c395611bfd05c653382fb1651042613483230866160c188843305c5015e02b93f88043479c3fe8f57063241540e9858105ee19542d5826521de215c40486f510061d24163904d06920a140d691d109d21c5c207872d0042154c0b84099821e0bec260893b0ffa4b942bd810880af1b6436d808309ca1b1c02b81a909a6135425d867714d229945338e0f1372294c52d81c301320b1c1c2823d0626298c49291071832065c15291a3080106a626984d50976042c5348a650662294c52d80f703520f3a15ec77321d506a63fe83c30f4a44f202bc4d30d86135436384e509c6020c36d86d900ae06a415e8313013106a636381a9057b042c594833115ea46b44f88abb0cc60bdc2c283c3062106a60f48319013206a48e4820b175106a609482a51b32335c198810f191a22a41ee87690e19015e2698057021e0cc204cd3ff0af9015e17d831909a6135425d867703522c8c15e80990ffa3d5c4e282dd15922cbc315826100ae2fb45a0409989a6390432682fb063219dc348869b12463d942d3852b06a2047c61e80bd01964a6c8ce873f217a333c69b839901be049438b87870e16106404c88d4857b193417d83191c6638d471b83a1057a1ff43fa869b1eca1d942bc84190de61e443c7879d0e6211f418884b4857b0c647ab89c522f227ea0d4c2fb035216ac17d92e503f72ae40ec833083531ff44e28330821315e43b340218b560082041c6db0212020c15e832d03521354136832f22ce1b0c136916d289e09b48b690b5052245ba0d4d3f9021327d404140e58bd23f3a041c0e5080e020c1f893771ffe4fe424540e581060cbc36d86c303c23f3c12281bb021245b40d480e51ece15a2072c27501c906a67b394930251042604186c3065e07841228fcf09aa138c1f886db035215a40fd810909160c2c1c141fb81060cbc26a83f1054a0f6a0d4c4d501060fc4197916f07b506861708e1f0266349a041cfff080e020c9fc848b0db60cbc04191f320120bd47ff83f10db20684274840f24aa06a45778af115ea2bcc4f185d3129506a60d48b4f1bbe111c6eb41a1a7f23ffc36d8001164611e436c8a3113da2bc402c85f12291020e1f884e31ffe101c85e806b22de0cb4036806f09ca472486681e1065e17a404593d10d7e1b6c34881a10e7e3e741a781fb1b62324420e8a31116210345728413036a)) (q (ReplayFast.packedGroup 6 0xc400e80971fbe0bd415f8069024e26e45338a6117de255a0b5c16b12b5049e00e8fdf05ea15fc00b40f1803a1ab41878031002e390c00e86a90b9a407404bc40f02b20afc03480971372299c5308bd712ad025e18d83d512f248244bf40638b7e340a01ec5e30fcd005e00b8330803704141f940178062007400880170b7e390c00d9081274652f42cb83ed09da4d7427587ff00770f342d1863501aa121402e8c1124961cac0788191005d006e268801729fa00742df803b012e004400d80310d1e07dc01e9483084a018c0938123094e42f40ba817f07be354409f81391dfe37ec31e9581210a00220bfc18d2b0208646568071030609f20bad4eb2b020c847718f0d068e181400441579d9e0f7c6564127803a16fca7e80631d9604a485d8fb70a35041e6568ee307be3b3a031c01d024a4b8c765403d89a2006c0fb801d0b7e0044018868f09de51ec8c885e30b4a331200bc03b0062006c008801d007a005c924812903ee472403184ef28f60e4476e80230a1d018e01e812923920074924801b002202949c6802301ea146a00bc0310076006c008803d020e134400e81f7024e00c401d801b0022025c00b803d020e13440ab84bb021635fc09782f51d120074004806304960cfca98880f1ee245e44ad417380ea01b4215415783ee12ec08581731afe04bc17a8a6504ca37142ee896d02ae1bdc56c4173803a049e09384ee82ab10846548ecc824f51ec8c88d4b024a3312083c03d0062004404b801d00be13ac0938071090a040408381830a6e13343fd942d02e5049e00e84ed00be00c400894db1eb603542d185972176094a01ec01d007a420409187ec807b00747db8031003613440fb80c5280e00f4067812702aa42ec28d4155a7b63312062c1050371025e4f78011127a005c4dc801b00ce020e0b389d880cf007416f835480370044921801d2786172c1e38ecb02161eb425d8fdf05ea00c41d5812528be103c00b80690486006c033806313dd01a60bf8b2280cf1754121801b1fca092c4ab4063849603fa01ec6ad298a1aba01dc011002e1cec018d0e3003b1b7400e80e100220894018801d0042260c535824b063241e44f94031803a0084595401d803a018c01e88951126019c36e8b23010616bc125815505ea1754190803b1c0e00fc40990770e7a1edc7ea80312a2606cc20783a328821bf438489ef042a29fc4d58bbb03a2059404b81f480cf00740318fbd02a9018e00e86dd16460554033806306361a9417a85d5039e1adc1ea84611356471c39c87db114e1d8c13c40678636055435282f50dba007459185d500ce01a40e7807b06d21adc1ea90fd08c2471c0198739114e2aa41a490ad0aaa155c7da406980ce07cc00886dd003a2c8c121831b02aa1a9417a85d5131203144a9866b177a069c24387db02160aac2f985e700d2430a062c011003a07cc4c480670dba2c8c121831b02aa1a8c1158175090d019e0f9831b02aa1a9435180110dba0074591824b12f22624033822b1fb2204c02b824b130e1f244b784c92a5e26642f38f55033e19ec9d785ef21e230641fe843480af492426880c500ad08ae33386691332261c8a2924909a20312033c011003a07cc36e8b230496262416c815505ea1754010895301aa19ac7e189870b0e25bc264806683e7055417a857e82ab0074008815512fd05d62a291e5055505560aa931d0c66007436e8b2313de14e42ea824b27260c0c0ba911f03e64ef440990770e7a1edc7ea840f042a51fc521421582da3db4a1481f483e727bc591939328fe28f20bac6dd003a2c8c0aa85cb08c200444f783210a7229fc0b58a75007652fc1e3953109ca0fd40ba881282d727bc9c98a190baa4ef4409907707ce27020aac3210dba14e400e8b2301060554554803d14a24e3c4f7403d803a1b7459180110079055636e801d164600440aa803d802e00f20aac6dd003a2c8c04183d50496004429c824306421b7400e8b230baa00eca208d8e81070074031c01112fd00ee2678a56803b004401d86dd02aa007404189590a7225e432f934112a20c7c4a280630a8a54543f78f5d02d5018e18f865f00c620440b5cfd70bba25b2031c263063e0b0c8ca89970c9e197c34490670f6a018c6158a83229211144c240838dba020c01dc01102aa14e400e897902d60c845e5803b01fd05ae19081f282ab1a9435182f5003a0084187821502aa0b3c199816b045608bc008894c845f194416385d50cbe1a249e0831f04c641b410f88111786304c5e38e7f0fd2093459d8047088a22348bb422b802224da0b5c30f042a055417a801d00420a640b58011126905ae18d846310221d242ea816b0aba156c436829a842b007436e8083002225620aac01102a905be2a2854b06e5055618782f5003a03fc00e865f0642118c40887490f6a24f416386512a2a49942a28fd123ca05948268a6281ff25e4121864f0aa61f041908463242a48249268bc31026203c12682c720ee3dc449b881d0a1203fc39787d502de055416d403b88c620443da88130f9241dc146865f0c9e16a42a9921524124934a8a8509048e0e845fd803b0a5a250a0f9d215042a2f0a06fc64f0ca2281a00ec225003901061d3853b045d007636e801d01be00841c5401d804207cc161804127260c7c5e182f50a720074112c017035d07ce190824b03e6) (ReplayFast.packedGroup 6 0x42dc80a83c524be151463694d50bd64edc1998bbf27a206148fb8f051e02054477f87d906960dfa024c41f09de178c3a985c1083e025caa9809d04ae31b4a6a925f1c9a0284197801106260122050c5e320fa41249e8862f0a66147c9434097aaa6025a024cc4700910276a6b87d109bd025e26f94d6812b004457a408d8caa09948df407581aa13449d1808d00ea0ddc27440758022035402b865b1eb6168c2c884d100be00a47d5943524861214241924500ea139c04a812f2392025c7878dad0a2250b204bc25b017502560088313024a05e412d8d7a80eb004424184851eb6165ca1a85bb09a201d4002833b0625023600880d5248650d42688fab0b763d6c02b805f032e196c0028313024a05e427584ed06b235ea041c011157501d600880d51eb64e8c02b84ed0cb6144401d837680d3125c76e4063802203ac525404b8096011c228404186720d0c19e83471d0d00c61ef8158803b17ac0cb401ba14e47ba00bc265064e0b72008c1dd002e00743e880170bd2005c00e80690062006ca7f801100c6010418794891afe403a020cb2314620c740204063803a005c16780690036231c6138c2306ea53fc59180df00c60024008901b195a2c8c518866512fa0cc44f681ef060644cc3a6406980c600c400b94ff003a004434785bf0bc2107c21282510b4a1f44167815913ea041a033cde3026238b2031c031002e0074008901b0d1e02e403185bf0bc21f0c20f94870b4a0e2431e946f0461018e00b94ff00624d9c123801b003a004459190310ad211043e8907500ce06ec51888c701f250246f18ee701d6264c9118a6c8063006c00b801d002200c412380691646018c3e88067128a26fc91189ae80d300c400d801729fe1acc00e868f0b7e40542f08e430f860adc31781c900d2089c60c87e680d34a1c27740638062091c00d801729fe0074008901b20621f4483a88c71846018c033c1eb002d018e5188b2301be25f4198922311a501064f6897d162a4a3453240318036005c00e819b164653fc008901b13da25f458a81af058e299490b928d0f462c6a00dc01700c617ac00e801100ce006c2b480828037005c0188063003a13bc033807500363edc31785eb29fe004480d868f001201042e59489013a4c7c0418071282a01a409480d1023d01a62f487d115420ae403482330a79020e3e880f880eb01ac05b821880cf00c400e801709de019c2f594ff002201d4037806b017202dc0598d890012146c88794070fc604bc18782bc80eb007400b801b0c5e17aca7f801100ea002412f87d10d9e38e403440758062007400b84ef00ce17aca7f8011203601041e885cb1fbe522404e841b00ea048c7208773057a047c1b693550fc602f47938f3b0e36366a020c031003a13bc2f5938d02e610ac16b804080eb00c400e801709de53fc2e5809d263e146a020c031003a005c27794ff00220ea41db947d0081006e00b8063006253fc00e868f203a1aa42c58075003501063f180d8803717ac04181590fa209c4167806913ea010476f8ee31bc63b3c6c58157017e0e741ec907100363b6c7d390fa810703140664075803a005ca7f86730cee01a616785eb0ace27d494a8ee680cf00c400e84ea80c7065400b4031802e0074202401b816e46442774017803a005c7ef8159002e00740188fdf00d2006c662947b09dd006e00b8069003a13bc00d919d016a078a00dc01d1fbe004400d8d4a802f007403484ef08f20c3c17a8083002e018c32f93bf0afe20443da8f631371018e034801d09de00c403a947b061e0bd40088083002e27bc190809500d2007427780671f7e01d40088031024a02bc03191571646524c2a640638d1e16fc03193f30bc6021a033c069003a13bc018807528f60c3c17a80110106005c046812500ce27bc1908095998a29440b38aa880cf0234092801d00d213bc018807528f611e418782f501c6020c00b8cc5064215fc0338a4d0bba206a046c01d00d213b42778da508b601b434780950d4e146c5a58231015a08e411b808c812b01a400e84ef09da116c22c807500221a3c2cd8129015e146a03ac01d00d213b4277830f0022020c00b80310b96407404e80f10762049405080ff1b4a02b422d84ed09de369422b807100ea18d43178111024e0ccc04a8f550ace025a093c6d5056a0b3a088ccfb03763a3c49840ff803a01a427783b10142172c2768011002e124c07f811104bd03fe078801d00d213bc1d88125061e004404180170062018c8ab809681e3007401885cb013a01a427684ef002e124c07880ff17e903c601885cb013a007403484ed09de005c24980f106b60fdc07fc1250142137c0568ca481e3007403484ed09760c3c17a8011010600c40788507052603fa078c0830cbe007403484ed097613bc23c830f05ea005c190917310221ed42bf8f63137d025e5918e4b021e05aa041c01700620afa034c017092606bc0088017092600c434b82bb0062020c5308017081e03c4034841f0106299c722862f14a6130c2ee90171372255c40982c718861e2c90b8545081243dc531408380d253f417a841f002e00c418d808313de025c093816792c62a2c2da85dd031d049e4bf81671571025e554897902ce2b6a041c069083e17ac018808312f205640b38ab481070c6c0ac8097251a020a04bc82b104e10bc49e4069802e)))) (q (q (q (ReplayFast.packedGroup 6 0xe262ff800a870b17f400543838bf6002a1bfc5f900150dee2fb800a86eb17d4005436d8bc6002a1b1c5e100150d862e1800a86bb170400543598b7a002a1abc5eb0ad1095612a800a86ab1834005434b883e002a1a1c42500150cfe211800a8533184c00542738c1e002a0b6c6170015018e031816d1b65042660a8108805f09cc01740f181e20a6219cc7e1032d0cbe0108b18865b03dc37d432780422bda16ec021146d0b2e01089f28483008455e40078042001a0ecc4a7012105ae01081f681cb0cbc07240b981720e4a0afc5a102bd054e010922c81c303dc972409984820cca00ac0b10595002e0058b27002a0b8c0ee401580162c9c0a9816b14ca0c640ee8021002a5414578913301322c8a00ac0e10017054c263849302d603dc2bf8a65051a00540ee800b03b202ac591428d87a212cc0e1415382d62c8c14682dd15e2054c2bb8a6482a70b740b581dd05c627b40a98b26851b0cc416e828d01aa077216ec2dd066201d40ee424f86320b1c82682d7069206b438b8741049d0b76518832705ba2c9a070cb2701c21f42193caf102d603dc5919019099a203c3788f65002a0c9c5328ba113d90c9e0b580ab03fa25f2192c32705050c8e1918d3b027e3baa191c14329650c7e69581391bb10c5e7848f00809b01342ca4275835e04b20b6c275037205b40d34313987249d419b431187d64fca187cc39056308a415843098b46531a183cc15030d0c061808ce0860b03dc0024039807211b217fc11d00a10b8607b957685af099416390a923a20a120cec5970b4619f423b8471090642e40ce923e830f0b5c0ec818703ba01d448d8321092603dc413882b12e619a480c89690396204440787b50de225fc2ee864d1d1a1a0c7058f65036a1e9c3d884b485af25fc163893c830f07640c3898283b30cc40ec8983064203dc16b897d0e3225fa16bc4c7064203dc2bf895703ba17ac17084b3002a25fc20f864d23560b5c3da85c10bc60304343894e85c303dc216896883b3077417082ff05c625f44ab81d912d10bfe170901520d6008c18a82e312ae25cc04c897e85fb436c71142e1830e0cc20e0c2cf0801061e2f481dd2872061c269802101fe0dd401693f92212042c24584a5071e44340ac93f9129e03dc2db81c1284a411440492e515e625bc410899885bb03c43e8429985ba3fd207bc30701ee0c1449e40f781ee0b8419840f781ee0bf414c800b0702070a17ec30513e60a6417180f685330bfc0ac829905fe0b8418289ef05fa193482387fd1eba280caa189f885330a6c17f82e101ee0c1417a81db29020bf4167830905de042c4d68299134a0c74761429981ee0b7414c84bb060a27bc32682e105fe0bf482387fd0f4a3dac4fc4309865e03da17fc0f7060a0c1c0fe893c85fb273425989f884bb097483142e181ee0bd402d42d9aafa0cc2141cbad101e0bfc8d290431edd05c60b881fe82133dd44f740ff804212aa011c02102121f4436882831f1203fc05690bd004603ec5a5428380421f44368912f23220a0c85e8b4a850700843e880fe8213008436782d90fa2416426990490da203fc0848001016e0cc41418a6714c6152c3c64283821e38f41918a2f1466287c4b38a2682130a0c32e8a3102d644ec57f8a6502122bc2108c211025103fe01086d105c103b674980ff01da3cf217dcdcb02763a52171c2dd00423fd216ec32f05b30774010863b0bd245b416c82e305ba3f3a171d0cd0da90b861d9833685bf3b2409d8de285bb077401086750cee122c8668c3885b746740f142d98cee0b3a16bc65f1006204487f92e480af015c06a41bb84c6512a031c06303750b46a9c83308207048c08180ce85931dc420a42c58b2a0cca008c01106b906a600881a8858700441b042bd802216ea15dc011215d0ae600883b8856f004478142b580222a8a02cc01100b10abe008892485570044a26429b8022250214cc011293d0a4e0088a1085070044858427f8022216213ec01110b509de008890e84eb00445aa4271802221fa137c01110f9099e00888ee84bf004450d4259802228fa12bc0111475094e008890284a3004456242438022278211ec011133908ce0088ae2845f0044542422b802229c2112c011138508660088b42842b004453b41f780222cb20fac011148107ce0088a2483df004452541eb80222d5a0e8c011148d07260088b5a8377004459e41b9802226820dbc011107106ce0088acc835f004418941ab802226c20d3c0111429066e00889f6832f00444fe4195802225220c8c0111419063e0088964831b00444c54189802225c20bfc01112b905d60088b2882e7004451a416b80222c920b4c01113e1059e008898082a300445344127802223aa088c0110cb50146028956f02d20bcc1e583cd005f09d401740ff87460e943df40f18022065a04dc26f0135038e07189f301e219d40ee802109aa3e5a078c01113e227bc4d489b90aee278a071c9ef16ea26a206fc27f07d103660db81ab0dc5033633b95268193008499f40bf825a032409740bb8eae337205bd35d09dd02860109074803b004400e409d8022311a024ce4d0092030404bc011061101262f185c1083e0fd4a6b80490b3e17ac1e88097041e004416789f51d9e3b8c76d839b03121e443bd82c506c63b54280865b08bd025e2f1875304b2170420f83f50092) (ReplayFast.packedGroup 6 0x3ec03c802501ea01ac0568edd09d60a9427482ad01a604bc047844506a9023e04784ea814302e4047c01d001501e602f802900f203ea033c4c7099a096406a82568003077400180f100421f44050800109de0b3c4fa808f00ce02dcaaf408f8916450c07c82af08ad021e441869c80070b8c001404986060632011c3dd1d61000e001808f025600841b18023014a35040d7402381fe000c047812b0252472401186c907ce008406683630d22151402483f3010e085c21190c1067e3e7405f80fb055a150c556833107020ada043c003011e06bc095406989de01a428d4049825235041c480b50b4a021c11183110091023e00183e7054a023c05fc0210a35023e047802307ce0084348822d034e13bc0828152811f000c011802106c6023c8e4822d025a029621381ae811f00841f382a50a36000e07f80cd0006048401080d709de1a441f88e4103b2048c063808f075602fc0f1400381fe0334720802101ae000c1f881d906c61a440ed81ef084e06bc097400381fe1a44066802101ae13bc1f88e4103b2000c04780cb076e0292065c0ff0d22033401080d709de0fc472081d90006023c08f80cb025e39040ec83b7035d035e066802301fe1b2401083630d22138406b816304ea331413942759c82472c1d4855e84e7035c230815882c703fc06b80cd1c8213840108363076609cc1ac836b00420d8c1d9834c81af536407f80cd024a2d2406b91c90046049427083e725ce1b24010816319f62e6c4fa9569089602720b1c0cd024a0f9c010836307e60bc416d820081ff0f9c01080cd02c613ac89780ff04ea032ca8e81fe84eb00840b184eb01fe0f9c897802318f604141168153884a12320a5c0af04e903fe1f3802102c613ac89783df00461a4407f8c7b045a052c1db940e81ff00840b183e709d644bc3ac84ec819b0d8c34881dd004600840a983e709a60334317863909d636948c8829f01fe44bc85e89f526ed050663a813d028231c20a1c637035d045e0a1811684bb0444232423f852e06ba0edc1db035e3c3a0edc6370c9204ba0e1c1af1a9506960948d4127e506162c880b10295058e33b839c829b0e2c1e4414ba17610aa0a1c143027a0504671414987ba3a2a08bc8ed1a8903ce25d8149029a052c66f407d8976050c03e40e587d6554426f40939a6a04fc764401f83b60c2c08b825d06c2018404990b7003d024e08b806104aa0392030c061055207f418581db012603cc0ba8163246e0c5407b81c307ae1ff47ae951b1595058e030809302ea07f4079830b0349024e04982a90cbe016408b81fd0616076c34a825506da0fe49a089f506420a5426386b9102205cc0b490670f6a2a0c34181850a8a08fc22c829681270aa432f811700c20c2c0b1805905b2200c3da88050f120fe49a0809313ea1a0c2a28297081e0f8c19842a983ee0c2c0b18061066212cc7c181a593ea0b3c07b8eb4822f0c2c07882a905863e0c0ba82d100c20aa432889f5022e27d416882a9034a0a560308330834b156c2a9865f0ca207a4263902310221d2483387b50d0a05cc131832922c20a543bf847d01d21e84838872f034a0a1a08bc117178e0ca412c42d181e207da154c16906160074182416383fa056208bc5d5098e3582079c2d102e9014e1e583c70b4604bc0958d4b2392045c253805300d637a419192d301e60aa40b1421d825603445a44203840634da0f7c40102da109c6bf41c98666071e156800a834f0e143994147835e031a0a2c1e9012e092c078800906ae0514195826d22ea045408e8147038e10745d98c3906264b5499b80f5043a23020a3c357061e439c1598193045210545d9831309de136a0a2c14513ea07a4125800906ae1e5c09d81351bc63ddc716414583d2092c00483570f2e025c07882f513ea3b241a4822d222a1dbc3b6876b1a6a38b483386f11eba051c0a281092a62069c0f7877f039111c67f486ba87db0f241f6400ba9e2002a078c5eb01e10136026800a88df36fc00542c5858a002a12ec25d00150336066800a8093012400540c18182002a14bc297001500ee01d800a818b17ac062401f803e002a1e4c3c900150cee19d800a858717ac16142f185e2002a235d46300151186a8c800a88bf52b4005421d8bd6087222ed46500151166382800a88af17ac9c6403d807a002a226d01f00150dde1bb800a8897373400543fb87f6002a224ce6f0015000e001800a888f518400544458bd63a0a220d339001510e66e0800a886f36b400544358c46002a218cd9d001510be360800a885b1aac005442b97ba002a214d05100150ad62f582b4884f533400542d585aa002a12dc25b00151096661800a88474eec00544218bd654b220fc5eb109110762f593c4882b17ac22044138a26002a208d4df001510362ca800a881356340054407ab16002a106c20d0015101628b800a8803544400543fd91ce002a1fcd37f00150fd6aa9800a85570aac00543f38ea6002a1f8d53700150fb6968800a87d3541c00543e7a02a002a1f2d50f00150f7ea6b800a87b31544005407780ee002a1e7c68700150f0e2f5940c877313ec00543b789f2002a1d9d25f0015017602e800a87634d6400543ab8962002a1d4d1b300150e8e83f800a8743414c005439da042002a1cdc56300150e66304800a8727181c005438f8c06002a1c5c6010015)) (q (ReplayFast.packedGroup 6 0x24412b404b807e0af400e80310d660ccc00d880f1ee2204483388130f6e1e2c19083d10b5a012c15d8099035609bc138825703e6097c4f5886b2946005c126837903a6043405440998102066c121822513d6102c81b8247014d02068b889910455012e03d803f003a00c4359833300ea012a03dc331006217549de880f1ee200fc0a8943102d10186140861f0515007600481e900621acc030801d05ea01ec2a281750a9602048f2819081030c84231880f1ee220443a4855d0aa605bc328904d20aa0b5c0e991d90e2d01ee190817508c620443da807a80ff08bc72d822480f7396c0b4401d8062007400286b30012018415e405b93de0bdc117404b80620c84359956500fd00fe00f800880370c849e0953100ce07d2004c09f02ce026c181800908f20bd404f801b268200c419085d513de0a4c02c8e8c8013026c17a824b003600c419085d50d6600fc35d8471102615143db8fd5081e00740049341078613bc02d84db0b9d00fe04d8303013e00c426782428067133c565401b80621754019803f0062006c03d807500660aec0b385d506421aec40b86f5101e3dc4408879510261edc39e885704f218ac313804b04a501ee01886b32aca025a019c151014216bc00d80310642175407b8719161a01d47078e1321f1006e018801b00660c8410a80f70e3229d2019c031003602842d785d5098e00cc07b922514cd00ce01881510037026419085d5049616bc6a183690d6e01ec1ea82f9039e1dac3ed80330afe489c1a48fd504ee020400d40a1830e05fa04cc18702cd00c600080a114d627cc18c81f70b560284186865523ce09945d690ef0ffa1d443e287dd0216043c7ab833110ae41540c381cd0b02028418681dd03ee029403a80b3006202dc8e48099064e45c405a4099866e0ccc9d78af7157a026458c40b783ba07dc8f388030e921954050830d025203747db81bb016a03141188d7b019d02d603a8241064e0b7419793af013354bc590403183ba05640fb80a10b9200c4094821b1f6e091c11889eb048100c68e48099006247f204cc633095e007416185970a360cdc10580988167479c40187490caa059414480dd042204aa052d1e710061d2432a912127423de4207841b0c662d341a982af0a8a0374a3491fc8143007c168809f81ee061c04dc01d028a001204ac1d71f623f2a048c4e509c20c5a047c00103ed020e4418923030d01fe99382b51e09019617b80f7003e054202fc0f702d20c0c0b3404981ee012419c402d853602749a0802d23920d7a016c09d27fe046498f809d03c2020c1768237236a4ffc116808f00ca07940168239004201fc1ac805f08da0a641be91c908c2024203fc07f0305023e04e9341059e00740f14065813a078404182ed04724d0416789f527fe08b408a8119009a02bc98f808f012a01940f881ed191d02560c081c506b20a62047c0f71a2e325c1a28149031d020e04e9341059e27d49ff82eb010602748da9341059e4ffc08c91c9011e01041c780b0811f4c7c3c084ee8107007416f407981ee253c18181aa80df3b0c09d8ddc8007000c1ae80e480db13b493a84ee80c700d401b8d79027e332a02fc35907d9015e216802480a7111c01240518572440a01dc36d04aa02641d04025807603dc00384bb004a13449e183210d72203c37881590b6e220c34d403f9a86061a01dc0070976009426893c306421ae44089067007605d404a81730f6605a201dc1750106001c2688095004a177400384bb09a24f0c19086b9101e3dc440887b50e92099c093803b08f601640b48e5b058e008401f81b50df21c4c16b949702a1008617a802080771774190883502d1009601d802507fa009401d8007009f139414b404387ba0562012c043023a013c00180530076001c2688057095e18cc21f8051015e04a406e82a50206033c039806b221602b42028025292e53244f98a4900c6249c1318a3680a3010c08e8057095e000c595800700a2146c2728159072227cc88582c7253633b2028c043023a015c2578051000e1344195863e80af010c08e803b000e134434983cd00ae10440c293f303f6146a02bc3cd0b220474028800709a21a4c00184e5086e06945bf80b1054a33b41958a488087000c0218053830e06e2021c097057a46640b5844f0d361ff47ab8a6b284627ca01dc545000e13442698af71656198c0ac81f7022627ca018c54502b22af40fb899f0fba1bc46c382e08043016c15e4007800e007401040078042001c7ad85a300ae4e8ca1a805f0192490c06a867d087604440ce80ef1f6e00c427484830076010c7df805302f2096c04f845e80a70af42d181af025e3c3c02991c903920fba01dc06d0136070a018c0d509ce0dda010c00700ae4e8c7ad805f09da13ac2428111004200ec0bb820c8043001c2758f5b00be035402b9243022210ec0ce84ed076a42ec2108bb3055a0c22003c05f004a01e40108007015a01bc059848d09d1001e03c805f18f6045c08e8031285a001a018c07900be05747e28c7b023a257c08b802127460af40038de9035e04949d8809b040e0504184823b06de00c416440078666001c001402180be009403580ad18f604740ff8021022e077c19982bd003a06646f4800b04aa06ba03cc05f004a00a407a806b015a3b7427584e900f203ec15681df285a028402f81df0052) (ReplayFast.packedGroup 6 0x7c19081871eea52443fe85dd1eba4efc565403382ea004e01085450026023c72d87ef1eba0c840ee808f00ea03348b9401383ba0024163854501ee004c32f8e5b01e21fc43f781590de23d741a5830701c2441c05185730b2e3f5c12a831508260252009c1dd0012008403a8331006600fc024839b098a004a024c661098a02a201fc1dd001200cc25d802100ea0cc407b8545022654540ac87f106961bc418380e122f6428c00f80a30aea12542768055073201e2019c1dd004201d419880cb001207742a2802100ea0cc40198159073600fa019c0f70966044c3128032807f0774004834b007e1fc437883e5060d00fea8a8661007d00860ee800900ce151403f8025000e008422e83f509762bcc1ad8049011e0c1c5e8880301361ed41cd809880ff019c2a2807f011e032412885dd04d22bca04cce5b0166545203fc37103ba03dc033854500fe2bcc1638037064d01fe052800903ba0f7c04c406780120774221806700fe00940528371013313b430584eb262a3d3a03fc067088601fc04b808900d300240ee869506960d74a2f811d223e4724319863900d10226004809903b901fe0ee80090696019c2219121014a13b2033c067001207740ac80250002195403f800903ba009400081590a8a0244331811280ff5434198406783ba00241ba84430a8a019c0478001057619a41dc81cd075a0c8435c8811101e1ed47b8905500fd019e00483990726151403380910cc6002432a80f72a2a1fc43fb8f710de21d1c37a8307220a428c12781fd014601e6209809e80cf002432a839907261514266832501ee012480c880f0de24414851818703fa028c2098a7e809301248814061813a02fc0d78eac8093464c72d4047a2ea025a01bc64d037e35843f88573249d00664fa83be8023197c00081090ffa3d7419093bf2a36276a000c1690032007c0b38001088600640ba8011019a45d4085808f06420c0c16386510cbe45cc0e58811102a1d243da8723006a396c7b18047074a0f4a000c009011e00640ba832106060b1c32f801100020aec40881cb0f6a091c7b18479080e053405284e8806b00d401b8060803305440b4808f06360bdc13280190cbe194404482c7248218b421e87450ed61fbc14283491cb6030c0d683a50dfe15fc13b401985ee023c2bf8218802300444fa808f0032131c03381970222098c09e8e7e8033023c1908079003e27d40728811102e1ed437a80d90432065c12c80490cbe396c7b18349074a006206cc159078205d44fa808f0642039440880e9102e1bd44078ff30f6a1e54833865f021a09fc13e81ab01b21ef430e861f094604c41cf40d993ea03641a4824901ce0e7c30f9093074a045a073c0eb02620b4c25183a529b903664fa82cf05ea00b41a2811f01ce0e7c8b080d881cf18ac130911081b300240738139153e0f6c18f8399044e398c06c8d32823f00241aa84e51d01045e849834904920b4c075843308a20a3c135410d811e197c3da83210606396c7b18349074a05cc00cc65120ce1d243bf8019037503a63da90670e92023c1908195047a253c131865105822a0c3d98c2b29ee03a41d2907108fa14741434079819a0024047832101ca20443da9067022e007c1b680790cd645ac073810c80f300244fa808f03a201e432f8e5b0396151412380c4821b002420683bd011e0c84072880f1fe620443da9067022e0d2c1e8801f0cd645ac08f8219046604c4086849e823f0024047866b04c60c84072881120ce0a741ae836d102e1bd43da8651079e0c0c0db81890bba047a08bc0090696023c190801f13de065c13f827d0356197c26393bf06da1034408880f102e0ef412190670f6a3fcc37a85dd022e016408fc00906da0d74107832107a227d4167821f1ac20f3c2a283a505ea00b406290d5063e089c20c80d90f4e1e4208bc00906960d740739143185618ac30f84a3079e042c8154111811e17740d9410d811e128c89e861d02ea12e40b987b10f7a424c3ce94fa820b002432680f7060e02ac8d58803099e1ed41e78a20820715fc53340ff80124c041ca87ce8167198405940f18c9a062c7b240e5811e45cc802823281bb1ff47ae93be814300241f44099814a0f7a009c0a10026026206bd1c9024a080a023c047008a053a06ac2d508dd034e9f783ba80a30cec04b40018002014201dc0010075033e00082c48023000400840cd800206a2065c001057d004e00080128193000415c40c780024452062c001055502fe00093b68173000443140b78002217a05ac001136502ce0008b388153000457040a780020cca052c00109bd02860008ace813f0004540409b80022cda04cc00115b902460008b2a810300044f9407b800229aa025c00115ed00fe0008b2080170a8400540338d3e3eec7fb4031a286087200ecd3d027e3bb200bc69502560b9412e40098012007c00e8017006200cc07b84bb000e0c8438c8b0c806700c4190801701ee220c411401d802e03dc0188321003a208c26380f7003a0c8441180f706421c64019401d8caa006e198857f1371005e018801d00f600fc3598333057a012c0ac800922424e841d78017003655941028397083e0b3436a401b80362044833832100ea001ca33808121e2138427283170335005e1e3801b101e3dc419086b30356097c00b810b241612b4827934328ce))) (q (q (ReplayFast.packedGroup 6 0x82011c0090016000c00782a7054600342264021954a3c2a00bc009001a003c0058003054e0a8c00984310899003e0058fb70012003c006800b0006005c010840726ba45d2010c009035e115401d40178012002c0019341002e00ec8e483f8802f00240ee800f06860d2c6a5400f801a2f4c0048013001a10c4005800f038e000a007c00f239204ba007c00f05d22812007c009002606bc11c83b0801b000c007800d22ea002412a81af013a34e40998e2e801b00240ee800d0046003c005945b002e009c036838f06fe00a403880fd00421a4c01283c70286441c0ad80de80430774004800b28b600340078023002e009c036838f06fe00a407e800300420292014c1dd0016034400980f5266e110c03a884306a2307c62d8c670cfe238c23f402783ba0024009833f06aa0e0c02881dd00120e0c1a5945b000603f401080a50d26129c0ed402383ba0024274835509d5005e0ee8009023a000c136800b003e516c052867d01de005c1a58343067e336415982e90681005e0ee800900160474001800f014a119c0778119001a01b41c780090006004c19580c101aa034c1ec400fa19a002412a800322ea06bc9ff400d83ba00240058101001a120c16a400d801604048b782a5000635040959175035d002e0048017001600340018cdd0542003c1d180228017077400b800b010a005c4af400b8012000c0068017002610c4004800b0851005e006919d217a0024009801700060a5c8ba81af0425005e9ae80290012000c8ba801307fa025a006c009001a000c0098027002e05b49ae83fd008d005e00180170019009e00680030052005c013402983ba13949ae81bc804f0024013800d0026472421a8009001a000c009829722ea052a013c1dd0012003400991c900a60a5c006808b0006051c195806f068e0bea00bc22d05610036006800f002e008e0d7809d1bcd005e1ff80bb023a53ac01981dc801f002412a400d870e0d1c68f40038012000c00682ff003e1a54011801713ea0b3c009836d03c200b400780291d863afc013815906ba083c05283e1018a02c41ed8c9f1a4e119c5bc8ebc804f0f441ee8027193d00b6004800d03c20db400f8003002e27d4167801305ea0bbc86a927103ce00b408a863b005e10a4122804d27e605840ac8155069e1102014c00903ba00340f0836d00060bfc00f86950046005c4fa82cf0026003c01483d106ba0ecc062820f014a02c427183e105e6110c1ed80310246119c076813f1a5a0cd46664029801e05640138031005204fc697806f228604a41488f7680530f74014813f1a5500a609a813b1c4600a46ec4031827e31cc09a813b1916320c014c119082e3dda013c0af024a0682007c00903c20bbc93881e71d6a3ac408a804d02b20f7464e80af27e610a2006c0090006005c4fa82cf00260a5c03040038012005c009829700be00240ee836d0046005c4fa82cf0026009c0018235045a08dc0b680c50532399c02b84e302b202bc1ac800102aa04a41d380832286200c17e8e270e920f7401a8ca71946003464140038012004c16789f5002e008c013836d0062010417386950046005c4fa82cf002633b48a188dd0252000c221846701da003c01f8cf68007077400480f901f6000c9ca400f859e005c4fa802311ba450c00980450266388c7158d751c4a003c01480bd25d2068c0d8817b1c29003e46e8e25228635d473680fb1c42110c2018209001e03fa018cd2502663872013c0c7014e3ad47588115004e3494018956924ea122c7bb8e6d1d66110c035811b09ee0802018c35f2ad1009e004836d045a472406280431939008e004801713ea0b3c0098027006201241168437018e029c067801f02b202bc0168c9d00463ad2024c9f5059e01247db87368093281401840418012005c009823e806327d41678031026d00fe66692d71a5900c600b89f5059e0774a3584e8804f002400b8013004e11bc01881dd0012009c00b89f5059e004c274803f022a47247e0843500fa05647708caa807f002400b82cf00260a5c0d78040804f005c01390cd002e009c018d1c903f2450c094402782fa27d416781dd004e03cc96984e8804f34c409f8ec4802f00240ee834b0026005c0138d7f006213941fe403183ba002400b834b059e27d40138d7f003e0494018403381ee0002018c00903ba001c1a190bd00624dda013c00903ba005c1a189f5059e009c27290bd2abe024c063835e804f005c013800903ba0d0c85e8170804f07740048007002e0d2c0ac834313ea0b3c0008355217a4ddc1af80c706ca2f4a00bc00903ba00cc1a58159068627d416780a706da005c11691c9015a0f240a680270892041a00bc1dd0012007c34a834b19da04dc8a190bf025219149718359095e005c23480a4806727d4167803303f2450c502813680670774004834b06860b3c272803f228604ac094815f0092070c9718695006501261678d410da900fe4fa81c080670eac36a4021a4fe0772009c01301220774009802100ea00cc3358667007e08640e881eb1fe208bc02d857e807f00240198667002600842a2803f003e0c840c38f75100a1ff483b8f5d22aa0124a998adf07362b6a024c1dd00ea54ea01fc1dd0026008403a803f14ea2b2c18d84cf050500fe07b8013020500ce0ee8013004201d4019803f14ce03dc046403f8caa) (ReplayFast.packedGroup 5 0x20400181dd002a27bc23c865f0002056400b81870022171c2a280a0802f0774004800102b20d2c1ae80730146328412a84128003000c00a89ef0cbe220c07b8479000216dc7b283650ffa376c7ae8545003a000c00a847913de197c44180f71eca200c3da86850ffa3d7400b84bb067a45ca00bc1dd002a04041b284ed03ba139c2708954802b00240ee800313de003c07b801507e205640128f650ffa3d7400b865f00424e2c4ed40218cbe03dc06e8f64802f000c04040158012000c0ee800f110603dc4f78001002a056401285b71eca1ff47ae801707260b2c00ec00303ba197c0088187003e4794010801d202d008600189b7197a277200ec003098617749bd89ba8033000c26389da802f077400189ef001e03dc00a81591eca1ff47ae84e90976440c00b40158006077400489ef001e0d2c27484bb001a0d74000806b002e00440c380a323d647ec2c783e504aa067c00a838c802f077400182ca801b077400180090696448400b40018006038c00181690012000c0ee8001004a0564006801f13de061c18388030f6a00640098011097613aa00cc003110603dc4f789f5016e02e405a83310cca424c8a484dd074a0c741e9832c800300240ee80030002003400f89ef0696028427484bb001e005e16580138156061a007c00302d10006004800303ba00344f789f50a8a00041a584e90976003c0b480f7006d003e00481dd0006003416583f08003077400480030a8a007c00689ef13ea009400784ef09d2000425d80f7110600dc18393f50169003e0048159003e1a544fa82cf07260dec1c2860b003219140f186d502ae0b9c01c400d83ba000c23c848501c602044fa89ef003e4f0c02c86850fe21fbc3788f5d060e06ac0cd8f8d0485002e0ee800906960d7401e400380160bd4006809d2682000a006c065001700240ee800d0016004c1a582968017077400b800700160004007400b83ba002c0ac8017000e0d9200bc00903ba0034009804f001f0024006801307f900360068003012e0cac0f0917502320774004801306da0ecc012800327a2064c007935d045205b2007c1dd0012000c5d98c39014a01b4077805c801b0774004800300260034003802509ca0f4423591c906da015c0608077085e03141118221035e048406b936900c6344400e945b04f600ac0ea813f1a49003600481dd001a002c00081af066212cc0ac80c100050036001934103ba0004198818703ba0004006807b0caa09940878300801b3dd43fe8f5d0006004c006902706e500367ba87fd1eae52da005c1dd0012003400580030026003c15182a7002e0d0c01185930b421664204801509ca)) (q (ReplayFast.packedGroup 3 0xc846b38e0700310006001800903ba0014000834b06ba003c4f7808101c60c8400f818700260db42638104800b0774001800f01ee27bc1658011030e007c00d4001801e03dc0008005002a0774004834b07be13bc22d823106da0fca00ac1dd00120d741a594d5024a0f7c27783fb07ee163c22983c50872472c06d40018662000c0b481dd00060024000801502b20d2c04489ef0102278c00884bf030e007c05189b907ee54fc4f4836704b6104a00ac0f7051a13740254001800600040b4400b80d2025a000c00903ba0054000800709c2138c34980f700d60094002835d29aa11ac1e380ad024a002c19b40018006) (ReplayFast.packedGroup 1 0x481dd00060004012834b2242001c25d807513de003c006800a8003000c007800102b216dc1b280f713de021c3fe8f5d0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28438 : (runProg 6 (evenMask 217) (s28438,get4 s28438 0) p28438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h42 h64 h78 h87 h90 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u16 Z758 16)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28438 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,(R (R Z5401 u48 48) u90 90),Z1107,Z1107⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,⟨Z2899,(R Z7277 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z182 1),Z4364,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1309,Z5576,Z1309,Z1309⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z6750,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨(R Z3073 u64 64),Z7640,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4612 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1509,Z1509⟩,⟨Z2560,(R Z6928 u110 110),Z2560,Z2560⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5155 u42 42) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1156 87),(R Z5456 u103 103),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2071,Z6526,Z2071,Z2071⟩,⟨(R u57 Z2919 57),Z7346,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4475 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1372,(R Z5687 u48 48),Z1372,Z1372⟩,⟨Z2320,Z6831,Z2320,Z2320⟩,⟨Z3183,Z7675,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z683 78),Z4688,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5782 u42 42) u106 106),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2613,Z6979,Z2613,Z2613⟩,⟨Z3427,Z7810,Z3427,Z3427⟩⟩,⟨⟨Z967,Z5192,Z967,Z967⟩,⟨(R u4 Z1836 4),Z6146,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z7178,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4256 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1179 87),(R Z5492 u48 48),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2131 u106 106),Z6622,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z7385,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4554 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,(R Z5721 u103 103),Z1398,Z1398⟩,⟨(R u15 Z2414 15),(R Z6873 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3244,Z7700,Z3244,Z3244⟩⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R (R Z5081 u48 48) u90 90),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨(R u32 Z1617 32),Z5828,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,Z7003,Z2663,Z2663⟩,⟨Z3548,(R (R Z7839 u64 64) u110 110),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5337 u90 90) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z6250,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z7226 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4310 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,(R (R Z5545 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2228,(R Z6686 u64 64),Z2228,Z2228⟩,⟨(R u57 Z3001 57),Z7554,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4576 u42 42) u106 106),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1472,(R Z5746 u103 103),Z1472,Z1472⟩,⟨Z2485,Z6907,Z2485,Z2485⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7727 u110 110),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5128 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),Z5982,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2692,(R Z7026 u64 64),Z2692,Z2692⟩,Z3593⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5371 u90 90) u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1945,(R Z6386 u110 110),Z1945,Z1945⟩,⟨(R u117 Z2834 117),Z7246,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R Z5406 u90 90),Z1114,Z1114⟩,⟨Z1998,(R Z6489 u64 64),Z1998,Z1998⟩,⟨Z2903,Z7285,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z208 65),Z4392,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1313,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1313,Z1313⟩,⟨(R Z2290 u106 106),(R Z6763 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7646,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4632,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1518,(R (R (R Z5769 u42 42) u48 48) u106 106),Z1518,Z1518⟩,⟨Z2582,Z6948,Z2582,Z2582⟩,⟨Z3375,(R Z7790 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z940 u23 23),(R Z5169 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1814 u103 103),(R Z6086 u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2736 53),(R Z7124 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4150 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1161 87),(R (R Z5465 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2078 u103 103),Z6534,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2927 57),Z7350,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z296 15),Z4510,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1379,(R Z5695 u124 124),Z1379,Z1379⟩,⟨(R Z2342 u110 110),(R Z6835 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7686 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4704,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u15 Z1572 15),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2623,Z6985,Z2623,Z2623⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6170,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z7182,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1193 32),(R Z5507 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2196,(R Z6638 u110 110),Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z7395,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4562 u42 42) u48 48) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),(R Z5728 u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2418,Z6884,Z2418,Z2418⟩,⟨Z3256,(R Z7704 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z723 15),(R Z5086 u90 90),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5848 u48 48),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,Z7009,Z2668,Z2668⟩,⟨Z3566,(R Z7848 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6270,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z7232,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4328 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R (R Z5549 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R (R Z6698 u64 64) u110 110),Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7576,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1476,(R (R Z5753 u42 42) u106 106),Z1476,Z1476⟩,⟨(R (R Z2502 u80 80) u110 110),Z6911,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨Z877,(R (R (R Z5138 u42 42) u103 103) u106 106),Z877,Z877⟩,⟨(R Z1760 u106 106),Z6006,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u124 124),(R (R Z7033 u64 64) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3613⟩,⟨⟨Z1076,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1076,Z1076⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7254,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,(R (R Z5415 u90 90) u124 124),Z1119,Z1119⟩,⟨Z2033,Z6494,Z2033,Z2033⟩,⟨Z2907,(R Z7291 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z219 65),Z4408,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1349,(R (R (R Z5665 u42 42) u48 48) u106 106),Z1349,Z1349⟩,⟨(R (R Z2294 u106 106) u124 124),Z6798,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u78 Z1546 78),(R (R (R Z5773 u42 42) u48 48) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2601,Z6961,Z2601,Z2601⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩,⟨⟨Z945,(R Z5177 u48 48),Z945,Z945⟩,⟨Z1818,(R Z6100 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7131,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4160,Z35,Z35⟩,⟨(R u87 Z1165 87),(R (R Z5469 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2082,(R Z6566 u64 64),Z2082,Z2082⟩,⟨(R u121 Z2932 121),(R Z7361 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4524 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1388,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1388,Z1388⟩,⟨Z2347,Z6848,Z2347,Z2347⟩,⟨(R Z3209 u110 110),Z7691,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u16 (R u15 Z706 15) 16),Z4730,(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨(R u87 Z1597 87),(R Z5793 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2645,Z6989,Z2645,Z2645⟩,⟨Z3498,Z7825,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z986 4),(R Z5325 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z6210,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7187 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4288 u48 48) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1209 87),(R Z5529 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2215,Z6654,Z2215,Z2215⟩,⟨(R u57 Z2950 57),Z7512,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4567 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5732 u48 48) u103 103),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2428,Z6898,Z2428,Z2428⟩,⟨Z3260,Z7713,Z3260,Z3260⟩⟩,⟨⟨Z811,Z5098,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5860 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,(R Z7015 u64 64),Z2675,Z2675⟩,Z3574⟩,⟨⟨(R u53 Z1033 53),(R Z5358 u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨Z2806,Z7238,Z2806,Z2806⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4340,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),Z5557,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z6714,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R Z7596 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z535,(R (R Z4584 u42 42) u106 106),Z535,Z535⟩,⟨Z1498,(R (R Z5757 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6915,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z887,(R Z5146 u103 103),Z887,Z887⟩,⟨(R Z1764 u106 106),(R Z6026 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2718 u124 124),Z7044,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3617⟩,⟨⟨Z1090,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1090,Z1090⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨(R Z2881 u64 64),Z7262,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3934 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z5428 u124 124),Z1124,Z1124⟩,⟨(R (R Z2056 u8 8) u48 48),Z6510,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨Z2911,Z7340,Z2911,Z2911⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z4416,(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1365,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1365,Z1365⟩,⟨Z2302,Z6819,Z2302,Z2302⟩,⟨(R Z3179 u64 64),(R Z7659 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4674,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5778 u42 42) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2608,(R Z6970 u64 64),Z2608,Z2608⟩,⟨Z3418,Z7803,Z3418,Z3418⟩⟩,⟨⟨(R u87 Z954 87),(R Z5184 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1828 4),Z6126,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7171 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4181,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1175 87),(R Z5478 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u57 Z2102 57),Z6602,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z7367,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4540 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1392,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1392,Z1392⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6864,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z7695,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R Z5076 u90 90),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5810,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2659,(R Z6997 u110 110),Z2659,Z2659⟩,⟨Z3527,(R Z7831 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6226,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z7213,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z4305 u90 90),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u87 Z1218 87),(R Z5540 u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2221,(R Z6674 u110 110),Z2221,Z2221⟩,⟨(R u121 Z2977 121),(R Z7521 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4572 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5739 u103 103),Z1447,Z1447⟩,⟨(R (R Z2449 u79 79) u103 103),Z6903,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3293,Z7720,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z840 65),Z5111,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5867 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z7021 u64 64),Z2680,Z2680⟩,Z3581⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z5363 u42 42) u90 90) u103 103) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z6362,Z1935,Z1935⟩,⟨(R u53 Z2817 53),Z7242,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z4356,Z175,Z175⟩,⟨Z1299,(R Z5570 u48 48),Z1299,Z1299⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7633,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4588 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1502 32),(R (R (R Z5761 u42 42) u48 48) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6923,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R Z7764 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z897,(R (R Z5151 u42 42) u106 106),Z897,Z897⟩,⟨Z1776,Z6046,Z1776,Z1776⟩,⟨(R u53 Z2724 53),Z7086,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3633⟩,⟨⟨Z1100,(R (R Z5390 u48 48) u90 90),Z1100,Z1100⟩,⟨Z1973,Z6450,Z1973,Z1973⟩,⟨Z2894,Z7269,Z2894,Z2894⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R (R Z5402 u48 48) u90 90),Z1108,Z1108⟩,⟨Z1984,Z6474,Z1984,Z1984⟩,⟨Z2900,Z7280,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4382 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,Z5583,Z1310,Z1310⟩,⟨Z2273,Z6753,Z2273,Z2273⟩,⟨(R Z3074 u64 64),Z7641,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4615,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1511 32),(R (R Z5766 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2573,Z6929,Z2573,Z2573⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z5156 u42 42) u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1790,Z6074,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z7119,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1157 87),(R (R Z5461 u103 103) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2073,(R Z6529 u64 64),Z2073,Z2073⟩,⟨(R u57 Z2920 57),Z7347,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4476 u42 42) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1373,(R Z5691 u48 48),Z1373,Z1373⟩,⟨Z2321,Z6832,Z2321,Z2321⟩,⟨Z3197,(R Z7677 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z684 78),Z4690,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u15 Z1565 15),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2618,(R Z6981 u64 64),Z2618,Z2618⟩,⟨Z3465,(R Z7812 u110 110),Z3465,Z3465⟩⟩,⟨⟨Z970,(R Z5313 u90 90),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z6154 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7179,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩⟩,⟨⟨⟨Z88,(R Z4258 u90 90),Z88,Z88⟩,⟨(R u87 Z1180 87),(R Z5496 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2189,(R Z6626 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7387 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4556 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1401 32),(R (R Z5722 u103 103) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2415,(R Z6878 u110 110),Z2415,Z2415⟩,⟨Z3245,(R Z7701 u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u16 (R u15 Z715 15) 16),(R Z5083 u90 90),(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5835 u124 124),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2665,(R Z7005 u110 110),Z2665,Z2665⟩,⟨Z3550,Z7840,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5338 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6254,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),Z7227,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4311 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),(R (R Z5546 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z6690 u110 110),Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z7565 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z4577 u42 42) u106 106) u124 124),(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨Z1473,(R (R Z5750 u103 103) u124 124),Z1473,Z1473⟩,⟨Z2486,Z6908,Z2486,Z2486⟩,⟨(R Z3314 u96 96),(R (R Z7729 u64 64) u110 110),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z859,(R Z5135 u124 124),Z859,Z859⟩,⟨(R Z1738 u42 42),Z5986,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2693,Z7028,Z2693,Z2693⟩,Z3594⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1948,Z6394,Z1948,Z1948⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7247 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,(R Z5407 u90 90),Z1116,Z1116⟩,⟨Z2001,(R Z6490 u64 64),Z2001,Z2001⟩,⟨Z2904,(R Z7287 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z212 65),(R Z4396 u48 48),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1314,(R (R Z5660 u103 103) u124 124),Z1314,Z1314⟩,⟨(R (R Z2291 u106 106) u124 124),Z6768,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7648 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R u78 Z1534 78),(R (R (R Z5770 u42 42) u48 48) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,Z6957,Z2585,Z2585⟩,⟨Z3376,(R Z7791 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z941,Z5170,Z941,Z941⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z7127 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4151 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1162 87),(R (R (R Z5466 u42 42) u48 48) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2079 u103 103),Z6538,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2928 57),Z7351,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z304 u8 8) u23 23),(R (R (R Z4514 u42 42) u103 103) u106 106),(R (R Z304 u8 8) u23 23),(R (R Z304 u8 8) u23 23)⟩,⟨Z1381,Z5698,Z1381,Z1381⟩,⟨(R Z2344 u110 110),Z6836,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3206,(R Z7687 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4716,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u87 Z1590 87),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2634,Z6986,Z2634,Z2634⟩,⟨Z3491,(R Z7819 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z980 4),(R Z5318 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6194,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R Z7184 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1197 32),Z5508,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,⟨Z2946,(R Z7397 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4563 u42 42) u48 48) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u12 12),(R (R Z5729 u103 103) u124 124),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u15 Z2419 15),Z6887,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3257,Z7706,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z724 15),(R Z5087 u90 90),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u1 Z1663 1),(R Z5854 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z7010,Z2671,Z2671⟩,⟨Z3568,(R (R Z7850 u64 64) u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5355 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z6274,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z7234 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4330 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1250 57),(R (R Z5550 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,Z6702,Z2235,Z2235⟩,⟨(R u57 Z3012 57),(R Z7577 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4581 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1485,(R (R (R Z5754 u42 42) u48 48) u106 106),Z1485,Z1485⟩,⟨(R (R Z2503 u80 80) u110 110),Z6912,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3321,Z7738,Z3321,Z3321⟩⟩,⟨⟨Z879,(R Z5139 u103 103),Z879,Z879⟩,⟨Z1761,(R Z6014 u110 110),Z1761,Z1761⟩,⟨Z2715,Z7034,Z2715,Z2715⟩,Z3614⟩,⟨⟨Z1077,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1077,Z1077⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨Z2859,(R Z7256 u64 64),Z2859,Z2859⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,(R (R Z5416 u90 90) u124 124),Z1120,Z1120⟩,⟨Z2036,Z6497,Z2036,Z2036⟩,⟨Z2908,(R Z7292 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z228,(R Z4409 u124 124),Z228,Z228⟩,⟨Z1358,(R (R Z5666 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2295,(R Z6805 u64 64),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7654,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z619,Z4646,Z619,Z619⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5774 u42 42) u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2602,Z6964,Z2602,Z2602⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩,⟨⟨(R u87 Z948 87),Z5179,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7133 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4165,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1166 87),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u57 Z2095 57),(R Z6568 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7364,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4532 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1389,(R (R (R (R Z5710 u42 42) u48 48) u103 103) u106 106),Z1389,Z1389⟩,⟨Z2356,Z6860,Z2356,Z2356⟩,⟨Z3211,Z7692,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u15 Z707 15) 16),Z4732,(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5794,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2648,Z6990,Z2648,Z2648⟩,⟨Z3500,(R Z7826 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z987 4),(R Z5326 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z6214,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z7204,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4296 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1211 87),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2216,(R Z6658 u110 110),Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z7513,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4568 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5734 u48 48) u103 103),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2430,Z6899,Z2430,Z2430⟩,⟨Z3261,Z7715,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z814 1),(R Z5099 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5861 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R Z7018 u110 110),Z2677,Z2677⟩,Z3575⟩,⟨⟨(R u53 Z1041 53),(R Z5359 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1925,(R Z6290 u64 64),Z1925,Z1925⟩,⟨(R u53 Z2807 53),Z7239,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4346,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z5562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6720,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z7615,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4585 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1499,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z888,(R (R Z5148 u42 42) u106 106),Z888,Z888⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z7050,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3619⟩,⟨⟨Z1093,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1093,Z1093⟩,⟨Z1969,(R Z6434 u110 110),Z1969,Z1969⟩,⟨(R Z2883 u64 64),Z7263,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4125 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z5429,Z1125,Z1125⟩,⟨Z2067,Z6514,Z2067,Z2067⟩,⟨(R u57 Z2914 57),(R Z7342 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4420,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1366,(R (R Z5670 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2308,(R Z6828 u64 64),Z2308,Z2308⟩,⟨(R Z3180 u64 64),(R Z7666 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4676,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),(R (R Z5779 u42 42) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2609,Z6971,Z2609,Z2609⟩,⟨Z3420,Z7805,Z3420,Z3420⟩⟩,⟨⟨(R u87 Z956 87),Z5186,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),Z6130,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z7172 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4185,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1176 87),Z5479,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2121 121),Z6606,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),Z7368,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4544 u103 103) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1393,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1393,Z1393⟩,⟨Z2401,(R Z6868 u64 64),Z2401,Z2401⟩,⟨(R Z3235 u64 64),(R Z7696 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R (R Z5077 u90 90) u103 103),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨(R u32 Z1611 32),(R Z5815 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z6998,Z2660,Z2660⟩,⟨Z3530,(R Z7832 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5332 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R Z6230 u64 64),Z1865,Z1865⟩,⟨(R u53 Z2763 53),Z7216,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4307 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1221,(R (R Z5542 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2222,(R Z6676 u110 110),Z2222,Z2222⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z7522,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z436,(R (R Z4573 u42 42) u106 106),Z436,Z436⟩,⟨Z1469,(R (R Z5740 u103 103) u124 124),Z1469,Z1469⟩,⟨(R (R Z2451 u79 79) u103 103),Z6904,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3298,(R Z7722 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u65 Z843 65),(R Z5112 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5872 u124 124),Z1712,Z1712⟩,⟨Z2683,(R Z7023 u110 110),Z2683,Z2683⟩,Z3585⟩,⟨⟨(R u117 Z1058 117),(R (R Z5365 u90 90) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6370,Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z7243,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4360 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,(R Z5571 u48 48),Z1300,Z1300⟩,⟨Z2250,Z6734,Z2250,Z2250⟩,⟨(R u121 Z3040 121),Z7634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4592,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1504 32),(R (R Z5762 u42 42) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6924,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R Z7767 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5152 u42 42) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1782,Z6058,Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z7089,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3635⟩,⟨⟨Z1102,(R Z5393 u90 90),Z1102,Z1102⟩,⟨(R Z1974 u110 110),Z6454,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2895,(R Z7271 u64 64),Z2895,Z2895⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R Z5403 u90 90),Z1110,Z1110⟩,⟨Z1986,(R Z6478 u110 110),Z1986,Z1986⟩,⟨Z2901,(R Z7282 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4384 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R Z5584 u124 124),Z1311,Z1311⟩,⟨Z2275,Z6756,Z2275,Z2275⟩,⟨(R Z3075 u64 64),(R Z7642 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4616,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),(R (R Z5767 u42 42) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2576,Z6930,Z2576,Z2576⟩,⟨Z3372,(R Z7786 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z917,Z5161,Z917,Z917⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z7120,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4148 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1158 87),(R Z5462 u103 103),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2076,(R Z6530 u64 64),Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z7348,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z277,Z4484,Z277,Z277⟩,⟨Z1374,Z5693,Z1374,Z1374⟩,⟨Z2334,Z6833,Z2334,Z2334⟩,⟨Z3199,(R Z7681 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z686 78),Z4694,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1566,(R (R Z5784 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2620,Z6982,Z2620,Z2620⟩,⟨Z3477,(R (R Z7814 u64 64) u110 110),Z3477,Z3477⟩⟩,⟨⟨(R u4 Z973 4),(R Z5315 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6162,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z7180,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4272 u90 90) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1181 87),(R Z5500 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2193,Z6630,Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R Z7392 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4560 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1405 32),(R Z5723 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u15 Z2416 15),(R (R Z6880 u64 64) u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3246,Z7702,Z3246,Z3246⟩⟩,⟨⟨(R u15 Z716 15),(R Z5084 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5836 u124 124),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2666,Z7006,Z2666,Z2666⟩,⟨Z3563,(R Z7842 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5339 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6258,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z7229,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4312 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),(R (R Z5547 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z6694 u110 110),Z2232,Z2232⟩,⟨(R u57 Z3003 57),(R Z7566 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4578 u42 42) u106 106) u124 124),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1474,(R (R Z5751 u103 103) u124 124),Z1474,Z1474⟩,⟨Z2488,Z6909,Z2488,Z2488⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7731 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z864,Z5136,Z864,Z864⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨Z2699,(R Z7030 u64 64),Z2699,Z2699⟩,Z3595⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,(R Z6398 u64 64),Z1949,Z1949⟩,⟨(R u117 Z2843 117),Z7248,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1117,(R Z5410 u90 90),Z1117,Z1117⟩,⟨Z2003,(R Z6491 u64 64),Z2003,Z2003⟩,⟨Z2905,(R (R Z7289 u64 64) u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z214 65),Z4397,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1341,(R (R Z5663 u42 42) u106 106),Z1341,Z1341⟩,⟨(R (R Z2292 u106 106) u124 124),Z6770,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7649,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4640 u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1535,(R (R (R (R Z5771 u42 42) u48 48) u106 106) u124 124),Z1535,Z1535⟩,⟨Z2598,(R Z6958 u64 64),Z2598,Z2598⟩,⟨Z3380,(R (R Z7793 u64 64) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R Z942 u23 23),Z5171,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1816 u103 103),Z6094,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2738 117),Z7128,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4152 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1163 87),(R (R Z5467 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2080 u103 103),(R Z6554 u110 110),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2929 57),(R Z7352 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4516 u42 42) u103 103) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1384,(R Z5699 u124 124),Z1384,Z1384⟩,⟨(R Z2345 u110 110),(R Z6838 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3207 u110 110),Z7688,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4724 u124 124),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1592,(R (R Z5788 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2635,Z6987,Z2635,Z2635⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5320 u48 48) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6202,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7185,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4280 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5521 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2206,Z6646,Z2206,Z2206⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4564 u42 42) u48 48) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5730 u103 103),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u15 Z2420 15),Z6890,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3258,(R Z7708 u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z725 15),Z5088,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1680,Z5855,Z1680,Z1680⟩,⟨Z2672,Z7013,Z2672,Z2672⟩,⟨Z3570,(R (R Z7851 u64 64) u110 110),Z3570,Z3570⟩⟩,⟨⟨Z1023,(R (R Z5356 u48 48) u90 90),Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z6278 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2788 117),Z7235,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4331 u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),Z5555,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,(R Z6706 u64 64),Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7586,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4582 u42 42) u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1495,(R (R Z5755 u42 42) u106 106),Z1495,Z1495⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6913 u110 110),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3323,Z7739,Z3323,Z3323⟩⟩,⟨⟨Z882,(R Z5144 u103 103),Z882,Z882⟩,⟨(R Z1762 u106 106),Z6018,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2716 u124 124),(R Z7035 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3615⟩,⟨⟨Z1087,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1087,Z1087⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨Z2878,Z7259,Z2878,Z2878⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5417 u90 90),Z1121,Z1121⟩,⟨(R (R Z2052 u8 8) u48 48),Z6498,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨Z2909,Z7309,Z2909,Z2909⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z4411 u124 124),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1363,(R (R Z5667 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2296,(R Z6817 u64 64),Z2296,Z2296⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7656 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4648,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,(R (R Z5775 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2606,Z6968,Z2606,Z2606⟩,⟨Z3415,Z7801,Z3415,Z3415⟩⟩,⟨⟨(R u87 Z950 87),Z5182,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1825 4),Z6114,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z7136 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4178 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1169 87),(R (R Z5471 u42 42) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2099 57),Z6570,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),Z7365,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4536 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1390,Z1390⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6862 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3232 u64 64),(R Z7693 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R Z5073 u90 90),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R u32 Z1607 32),Z5795,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,(R Z6991 u64 64),Z2649,Z2649⟩,⟨Z3501,(R Z7827 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z989 4),(R Z5328 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z6218 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7205,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4300 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1212 87),(R Z5538 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2219,Z6662,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7516,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4570 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5736 u48 48) u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2433,(R Z6900 u64 64),Z2433,Z2433⟩,⟨Z3263,(R Z7717 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z819 1),Z5101,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),Z5862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,Z7019,Z2678,Z2678⟩,Z3577⟩,⟨⟨(R u53 Z1043 53),(R (R Z5360 u90 90) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z7240,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4352,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z5563 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6728,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z7620,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4586 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1500,(R (R Z5759 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6920,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z891,(R (R Z5149 u42 42) u106 106),Z891,Z891⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R u53 Z2722 53),Z7057,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3620⟩,⟨⟨Z1097,(R (R Z5387 u90 90) u124 124),Z1097,Z1097⟩,⟨(R Z1971 u110 110),Z6442,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2890,(R Z7264 u64 64),Z2890,Z2890⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4127 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R (R Z5444 u42 42) u106 106),Z1126,Z1126⟩,⟨Z2068,(R Z6518 u110 110),Z2068,Z2068⟩,⟨(R u57 Z2917 57),Z7343,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4472 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1367,(R (R Z5671 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2316,Z6829,Z2316,Z2316⟩,⟨(R Z3181 u64 64),Z7670,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4680,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2610,Z6973,Z2610,Z2610⟩,⟨Z3422,Z7806,Z3422,Z3422⟩⟩,⟨⟨Z958,(R Z5190 u124 124),Z958,Z958⟩,⟨(R u4 Z1833 4),Z6138,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7176,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4186,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1177 87),(R Z5485 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2126 121),Z6610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z7369 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R Z4548 u103 103),Z387,Z387⟩,⟨Z1394,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1394,Z1394⟩,⟨Z2412,Z6869,Z2412,Z2412⟩,⟨Z3237,Z7698,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R (R (R Z5078 u42 42) u90 90) u106 106),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5816,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2661,Z6999,Z2661,Z2661⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5334 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6238,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z7220,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4308 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1224,(R (R Z5543 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2224,Z6678,Z2224,Z2224⟩,⟨Z2999,Z7525,Z2999,Z2999⟩⟩,⟨⟨Z440,(R (R Z4574 u42 42) u106 106),Z440,Z440⟩,⟨Z1470,(R Z5742 u103 103),Z1470,Z1470⟩,⟨(R (R Z2452 u79 79) u103 103),Z6905,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3304,Z7724,Z3304,Z3304⟩⟩,⟨⟨(R u65 Z845 65),Z5113,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z5958,Z1718,Z1718⟩,⟨Z2684,Z7024,Z2684,Z2684⟩,Z3589⟩,⟨⟨(R u117 Z1059 117),(R (R Z5368 u90 90) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z6374,Z1939,Z1939⟩,⟨(R u53 Z2820 53),(R Z7244 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4361,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z5573,Z1302,Z1302⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6740,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨(R u121 Z3041 121),Z7637,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4604,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R (R Z5763 u42 42) u106 106),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6925,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R Z7768 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z913,(R (R Z5153 u42 42) u106 106),Z913,Z913⟩,⟨Z1787,Z6062,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z7091 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3637⟩,⟨⟨Z1104,(R Z5395 u90 90),Z1104,Z1104⟩,⟨(R Z1975 u110 110),Z6458,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2897,Z7272,Z2897,Z2897⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,(R Z5404 u90 90),Z1113,Z1113⟩,⟨Z1995,Z6486,Z1995,Z1995⟩,⟨Z2902,Z7284,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z207 65),Z4388,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1312,Z5586,Z1312,Z1312⟩,⟨(R (R Z2289 u106 106) u124 124),Z6761,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7643,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1515 32),(R (R (R Z5768 u42 42) u48 48) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2581,(R Z6931 u64 64),Z2581,Z2581⟩,⟨Z3373,Z7789,Z3373,Z3373⟩⟩,⟨⟨(R Z938 u23 23),(R Z5162 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1813 u103 103),Z6082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2735 53),Z7122,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4149 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1160 87),(R (R Z5464 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2077 u103 103),(R Z6531 u64 64),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7349 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4503 u124 124),Z281,Z281⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨Z2336,Z6834,Z2336,Z2336⟩,⟨Z3202,(R (R Z7684 u64 64) u110 110),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z695 78),Z4696,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u15 Z1569 15),(R (R Z5785 u42 42) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2621,Z6983,Z2621,Z2621⟩,⟨Z3483,(R Z7817 u64 64),Z3483,Z3483⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5316 u90 90) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z6166 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z7181,Z2753,Z2753⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R Z5506 u124 124),Z1182,Z1182⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R (R Z7394 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4561 u42 42) u48 48) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1407 32),(R Z5724 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u15 Z2417 15),(R Z6883 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3247,Z7703,Z3247,Z3247⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5085 u90 90) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5837,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2667,(R Z7008 u64 64),Z2667,Z2667⟩,⟨Z3564,(R Z7847 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5352 u90 90) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z6262,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z7231,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4316,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R Z6696 u110 110),Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7567,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R (R (R Z4579 u42 42) u106 106) u124 124),Z493,Z493⟩,⟨Z1475,(R Z5752 u103 103),Z1475,Z1475⟩,⟨Z2497,Z6910,Z2497,Z2497⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7732 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z873,Z5137,Z873,Z873⟩,⟨Z1750,Z5998,Z1750,Z1750⟩,⟨(R Z2713 u124 124),(R Z7031 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3596⟩,⟨⟨(R u117 Z1069 117),(R (R (R (R Z5375 u42 42) u48 48) u90 90) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z6402,Z1951,Z1951⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7253 u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z5411 u90 90),Z1118,Z1118⟩,⟨Z2030,(R Z6492 u64 64),Z2030,Z2030⟩,⟨Z2906,Z7290,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z218 65),Z4405,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1346,(R (R Z5664 u42 42) u106 106),Z1346,Z1346⟩,⟨(R Z2293 u124 124),Z6795,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7650,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4643,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u78 Z1536 78),(R (R (R Z5772 u42 42) u48 48) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2600,Z6960,Z2600,Z2600⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u87 Z944 87),(R Z5176 u48 48),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z1817 u103 103),(R Z6098 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2739 117),Z7129,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4156,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1164 87),(R (R Z5468 u42 42) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2081 u103 103),Z6562,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2930 121),(R Z7358 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4520 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1387,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1387,Z1387⟩,⟨(R Z2346 u110 110),(R Z6847 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3208 u110 110),Z7690,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4728 u124 124),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u87 Z1594 87),Z5792,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2639,(R Z6988 u110 110),Z2639,Z2639⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z984 4),(R Z5323 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6206,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7186,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1205 u8 8) u23 23),(R (R Z5522 u42 42) u106 106),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2207,(R Z6650 u64 64),Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R Z7511 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4566 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5731 u103 103),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u15 Z2421 15),Z6892,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3259,(R Z7711 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5092 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1689 65),Z5856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z7014,Z2674,Z2674⟩,⟨Z3572,(R Z7852 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5357 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u103 103),Z6282,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2789 117),(R Z7237 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4332 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),(R Z5556 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,(R Z6710 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R Z7587 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z529,(R (R Z4583 u42 42) u106 106),Z529,Z529⟩,⟨Z1497,(R (R Z5756 u42 42) u106 106),Z1497,Z1497⟩,⟨(R (R Z2506 u80 80) u110 110),Z6914,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z885,(R (R Z5145 u103 103) u124 124),Z885,Z885⟩,⟨(R Z1763 u106 106),Z6022,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2717 u124 124),(R Z7036 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3616⟩,⟨⟨Z1088,(R (R (R (R Z5379 u42 42) u90 90) u106 106) u124 124),Z1088,Z1088⟩,⟨Z1963,Z6422,Z1963,Z1963⟩,⟨(R Z2880 u64 64),(R Z7261 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R (R Z5421 u42 42) u106 106),Z1122,Z1122⟩,⟨(R (R Z2055 u8 8) u48 48),Z6502,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨Z2910,Z7334,Z2910,Z2910⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z4412 u124 124),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1364,(R (R Z5668 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2299,Z6818,Z2299,Z2299⟩,⟨Z3158,Z7658,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z632 78),(R Z4656 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1554 32),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2607,Z6969,Z2607,Z2607⟩,⟨Z3417,(R Z7802 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z952,Z5183,Z952,Z952⟩,⟨(R u4 Z1827 4),Z6122,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z7157 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4180 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1172 87),(R (R Z5472 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2100 57),(R Z6598 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R Z7366 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4538 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6863,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R Z3233 u64 64),Z7694,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R Z5074 u90 90),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨(R u32 Z1608 32),Z5806,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2658,Z6992,Z2658,Z2658⟩,⟨Z3505,Z7830,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5329 u90 90) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6222,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R Z7211 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4302 u90 90) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1215 87),(R (R Z5539 u103 103) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2220,Z6666,Z2220,Z2220⟩,⟨(R u57 Z2955 57),(R Z7518 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4571 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5738 u103 103),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2439,Z6901,Z2439,Z2439⟩,⟨Z3292,(R Z7719 u110 110),Z3292,Z3292⟩⟩,⟨⟨Z833,(R (R Z5105 u42 42) u106 106),Z833,Z833⟩,⟨(R u65 Z1700 65),(R Z5866 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,Z7020,Z2679,Z2679⟩,Z3579⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5362 u90 90),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1929,Z6358,Z1929,Z1929⟩,⟨(R u53 Z2809 53),Z7241,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4354,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1282 u90 90),Z5564,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z6729,Z2241,Z2241⟩,⟨(R u121 Z3038 121),(R Z7626 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,(R (R Z4587 u42 42) u106 106),Z543,Z543⟩,⟨(R u32 Z1501 32),(R (R Z5760 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6921,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,(R Z7762 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z894,(R (R (R Z5150 u42 42) u48 48) u106 106),Z894,Z894⟩,⟨Z1771,Z6038,Z1771,Z1771⟩,⟨(R u53 Z2723 53),Z7084,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3621⟩,⟨⟨Z1098,(R Z5388 u90 90),Z1098,Z1098⟩,⟨(R Z1972 u110 110),(R Z6446 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2891,Z7266,Z2891,Z2891⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4128 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1127,Z1127⟩,⟨Z2070,(R Z6520 u110 110),Z2070,Z2070⟩,⟨(R u57 Z2918 57),Z7344,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4473 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1368,(R Z5677 u124 124),Z1368,Z1368⟩,⟨Z2319,Z6830,Z2319,Z2319⟩,⟨(R Z3182 u64 64),(R Z7672 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4684 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1560 32),(R (R Z5781 u42 42) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2611,(R Z6978 u110 110),Z2611,Z2611⟩,⟨Z3424,(R Z7807 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u87 Z961 87),(R Z5191 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1834 4),Z6142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7177,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4254 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1178 87),Z5486,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2128 121),(R Z6614 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7380,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4552 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R Z5719 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2413,Z6871,Z2413,Z2413⟩,⟨Z3243,Z7699,Z3243,Z3243⟩⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R Z5080 u90 90),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5823,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2662,(R Z7000 u64 64),Z2662,Z2662⟩,⟨Z3547,(R Z7837 u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5336 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6246,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z7224,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4309 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),(R (R (R Z5544 u42 42) u48 48) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2226,Z6682,Z2226,Z2226⟩,⟨(R u57 Z3000 57),(R Z7527 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R Z4575 u42 42) u106 106),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1471,(R (R Z5744 u103 103) u124 124),Z1471,Z1471⟩,⟨(R (R Z2453 u79 79) u103 103),Z6906,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7726 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),Z5114,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5962,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2689,Z7025,Z2689,Z2689⟩,Z3591⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1942,Z6378,Z1942,Z1942⟩,⟨(R u117 Z2833 117),Z7245,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4363,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1305,(R Z5574 u124 124),Z1305,Z1305⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6747 u64 64),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3072,(R Z7639 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),Z4608,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R (R Z5764 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6926,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5154 u42 42) u106 106) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1788,Z6066,Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z7110,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3641⟩,⟨⟨Z1105,(R Z5396 u90 90),Z1105,Z1105⟩,⟨(R Z1976 u110 110),Z6462,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2898,Z7275,Z2898,Z2898⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28438 ok28438)
