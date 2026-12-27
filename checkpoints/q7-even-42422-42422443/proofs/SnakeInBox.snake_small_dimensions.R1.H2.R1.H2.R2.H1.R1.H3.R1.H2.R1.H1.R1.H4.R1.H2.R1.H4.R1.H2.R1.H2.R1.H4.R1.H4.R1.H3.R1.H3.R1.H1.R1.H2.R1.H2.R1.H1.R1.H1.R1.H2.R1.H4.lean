import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 15033172012) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 8265060181606887161914) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 7674674279463350894614) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 12482723847) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 131955757547606) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 8412724221582542372950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 8117423167627042734118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 123151745122309) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 117658348077140) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 1022425978875985968) (lf 118211661586583) (lf 118211661586583)) (lf 139104597410012)) (node (node (lf 12550660251) (lf 963882476215304197) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 1117015860944044076) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 9396011020) (lf 53332555735073) (lf 53332555735073)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8855401027962940342330) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 104463939911706) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 15033491552) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 138554572243056) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 1022425976460066828) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 11811930160) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 837765192095219717) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 1135033560538775654) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103972048106303450790821912) (lf 972881979761164350) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211529)) (node (node (lf 855771900802187406) (lf 131950321729620) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926681115941660810297348) (lf 9298077843139431333934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 103363622961166) (lf 843875) (lf 843875)) (lf 3547567))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 59926672416781) (lf 123157785346106) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 9150548943038434689100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 7010510435711887654948) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938927759) (lf 16912539772) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 963865988372807726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 1022413882503069718) (lf 1728659) (lf 1728659)) (node (lf 112434676557187076642734132) (lf 114361826410556) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7895918115861830975622) (lf 837768495663366196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 963869282075574316) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832722075) (lf 811102) (lf 14832722075) (lf 14832722075)) (lf 3195157)) (node (node (lf 15100813457) (lf 1080989262411497477) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 837768492375031860) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490127))) (node (node (node (lf 598033) (lf 125353386082309) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 123159127523406) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 9298239990318203011150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 7674728330355460833316) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 95666571690028) (lf 2214731789) (lf 2214731789)) (node (lf 4228325427) (lf 1026922980225876026) (lf 4228325427) (lf 4228325427)) (node (lf 102762974726248130400518164) (lf 1022435873407041568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988130136120) (lf 13154107460) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10805780631) (lf 918836583665713157) (lf 10805780631) (lf 10805780631)) (node (lf 105015844126878) (lf 1135019264605519916) (lf 105015844126878) (lf 105015844126878)) (node (lf 139103322218701) (lf 7231862344203410636812) (lf 139103322218701) (lf 139103322218701)) (lf 3211553)) (node (node (lf 810740302977712260) (lf 13825720398) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 1026919677798547508) (lf 14027399365) (lf 14027399365)) (node (lf 16175128745) (lf 7674701299961603538964) (lf 16175128745) (lf 16175128745)) (lf 3342685)))) (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 16643981356) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 7231979443291280621590) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 13691314252) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 126458870415456) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573325) (lf 9298167937122211463254) (lf 123709085573325) (lf 123709085573325)) (node (lf 958547) (lf 7010591507102250238000) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 125351036813317) (lf 1812127763) (lf 1812127763)) (node (lf 12416622761) (lf 138549069316180) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068054) (lf 11811971120) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1139544861982818492)) (node (node (lf 88521357615255) (lf 1080976069681348684) (lf 88521357615255) (lf 88521357615255)) (node (lf 5570650179) (lf 8264952088618760306734) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738600452128) (lf 7305586271203111387150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 12080283700) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986468854513834) (lf 7674638256163890004000) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9887797105876965343236) (lf 15435874309) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 112160789856300) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 1022413881966198798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1108019663920054450) (lf 7305766438277950718008) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981059645284720644) (lf 95666437783598) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105016045559963) (lf 918829986595848236) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930391) (lf 1022431477910601798) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 158331889188880) (lf 138546787287045) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 1135002771931168814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (lf 3342661))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 136351925076026) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 8855464088253328293964) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 7010591500505180471332) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198697611) (lf 98966650789940) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916265447589) (lf 1080959578684653614) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995625029) (lf 124804636852246) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 7969876249829001691198) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 98964972666932) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 918836583665713196) (lf 139100906021045) (lf 139100906021045)) (node (lf 120960373571738) (lf 78074720927756) (lf 120960373571738) (lf 120960373571738)) (lf 3326229)) (node (node (lf 11476967587) (lf 1135032459349426276) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 7600977391653600460852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208364209366475784230) (lf 7010510426915794632724) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3260753))) (node (node (node (lf 1187975) (lf 1294343) (lf 1187975) (lf 1187975)) (node (lf 131403384938639) (lf 136353267253326) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 1026943867054456916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 120957285662756) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 102258474057733) (lf 5436088337) (lf 5436088337)) (node (lf 3825524759) (lf 112160789921868) (lf 3825524759) (lf 3825524759)) (node (lf 52232775720983) (lf 1022420480512458788) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114361) (lf 990906273539784784) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393365) (lf 102260219002885) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 1135020364117164076) (lf 12819308721) (lf 12819308721)) (node (lf 6510338127) (lf 8117360102938608271372) (lf 6510338127) (lf 6510338127)) (lf 3260709)) (node (node (lf 1026919682362613892) (lf 15302115428) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1712329) (lf 1135006070466052148) (lf 1712329) (lf 1712329)) (node (lf 16175112393) (lf 114359142055956) (lf 16175112393) (lf 16175112393)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 8855364999165921312826) (lf 59928820162573) (lf 59928820162573)) (node (lf 614443) (lf 114359276273686) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 688133) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 126459138850916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 9298194964217533874272) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 7231979457584931782704) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 126452897726508) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 1117010365936238678) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 882806688678707256) (lf 1777753) (lf 1777753)) (lf 210014103650366)) (node (node (lf 105014166282391) (lf 1135019265209892940) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 837765193840148526) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 87970459942926) (lf 123709622460577) (lf 123709622460577)) (lf 3277113))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 126455917625396) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9298239979323086733370) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 103364830920736) (lf 7584194637) (lf 7584194637))) (node (node (lf 79174300680324) (lf 16107217008) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286613) (lf 123155906297900) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609772716176) (lf 15234875406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131093) (lf 104465953177656) (lf 8121131093) (lf 8121131093))) (node (node (lf 98966046916740) (lf 1008901983103090734) (lf 98966046916740) (lf 98966046916740)) (node (lf 855787295844221098) (lf 1008901980485435436) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 1022435876628267088) (lf 136904298930377) (lf 136904298930377)) (lf 3260685)) (node (node (lf 1297089471455625232) (lf 1080981565829988357) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 9150593962542034059310) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568224772871192612) (lf 5903633724897170210836) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3260743))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1008919572671791182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 925807) (lf 7231970443788607258660) (lf 925807) (lf 925807))) (node (node (lf 7600842263877932630150) (lf 117658348077061) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 98966650388532) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1022431474957811738) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 936853182406590526) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893719) (lf 1008905281503756340) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 1080966172666970156) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057749) (lf 81373255860236) (lf 68725987057749) (lf 68725987057749)) (lf 3277079)) (node (node (lf 12013887651) (lf 1135039056553410672) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 8412634130898297126964) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 8117360107336654782484) (lf 15503777959) (lf 15503777959)) (lf 3490133))) (node (node (node (lf 1187973) (lf 1105964) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 15301640276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1035953265466703956) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 7010591501604692099110) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 112155286667271) (lf 11879456911) (lf 11879456911)) (node (lf 4228177943) (lf 1117004868378099788) (lf 4228177943) (lf 4228177943)) (node (lf 52232641372183) (lf 1022420480646676518) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 14496284760) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 1008908577555300357) (lf 14564139161) (lf 14564139161)) (node (lf 12685090977) (lf 126450682986540) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051161) (lf 103363488743436) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 96218610196643) (lf 16912728188) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893214411) (lf 8486511179185817124916) (lf 13893214411) (lf 13893214411)) (node (lf 16712081609) (lf 6789122477532624715798) (lf 16712081609) (lf 16712081609)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 1384613) (lf 123156980039726) (lf 1384613) (lf 1384613)) (node (lf 100344827939109294114947084) (lf 1026922976333430842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 96767358402586) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 14362386518) (lf 10403045515) (lf 10403045515)) (node (lf 483379) (lf 131956831289446) (lf 483379) (lf 483379)) (node (lf 123709085556937) (lf 1022405085738827788) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 114361021104176) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 136348368306220) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1117015863494377568) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 1022431477239513148) (lf 53332287332425) (lf 53332287332425)) (lf 3482023)) (node (node (lf 105014032031887) (lf 117656804573268) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 9297996778346138517550) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823778976) (lf 8117360104038119899150) (lf 123709823778976) (lf 123709823778976)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 112162668904506) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 1008918473160163404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 114359947362336) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 16644104312) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 837765198806204462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 1022418280415428628) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 12348801080) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 1116988374025961518) (lf 118207768879251) (lf 118207768879251)) (node (lf 855786745484361882) (lf 837768490630152236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570648) (lf 124809066037336) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244303)) (node (node (lf 10805829777) (lf 1035951068658057312) (lf 10805829777) (lf 10805829777)) (node (lf 127008023060679) (lf 8855473078959908634670) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 84672327663636) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 335877) (lf 112159246352389) (lf 335877) (lf 335877)) (node (lf 91277957943850287122169870) (lf 136353133035596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 8486529207877977800782) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7305766427282834440228) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 131951999639664) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 927843788423544890) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 1022413883174158368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 120959030493246) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1080962875541815348) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 963882476215304236) (lf 12819325103) (lf 12819325103)) (node (lf 1567320846489067604) (lf 6493974566855176880140) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3195163)) (node (node (lf 55528894341157) (lf 11678236718) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8412643138097551884340) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 101165002326036) (lf 16711999717) (lf 16711999717)) (lf 3211609))) (node (node (node (lf 1253521) (lf 12080685108) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 16912449620) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1080990361923141716) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 7010609516003201613862) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 8926167084) (lf 14026940557) (lf 14026940557)) (node (lf 1396149972701069334) (lf 1008919576832639054) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 119311441748119) (lf 15235072038) (lf 119311441748119) (lf 119311441748119)) (lf 1711436585126035516)) (node (node (lf 155032951603210) (lf 1080966174076698682) (lf 155032951603210) (lf 155032951603210)) (node (lf 104466222612640) (lf 1080981565829988396) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018337) (lf 108861046964236) (lf 53332690018337) (lf 53332690018337)) (lf 3440943)) (node (node (lf 1035920284480454790) (lf 13690830892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 9150611980239078457396) (lf 13893198019) (lf 13893198019)) (node (lf 1080990369708572840) (lf 8117315072439892623382) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 15301640236) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 8412634134196832010298) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8117396137233185439766) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 12483354682) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 136353804124246) (lf 11879702697) (lf 11879702697)) (node (lf 101553901283135817486237712) (lf 8486511197877514797142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 104464745218086) (lf 16174948529) (lf 16174948529))) (node (node (lf 1204243) (lf 123154228576300) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 125354929586260) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1022431476434206768) (lf 135804116066455) (lf 135804116066455)) (lf 139104597409980)) (node (node (lf 12550627475) (lf 1008918475643289676) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 1080989262411497516) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7010429358823966933006) (lf 53332287299617) (lf 53332287299617)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 102266661453876) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 9150548933142830039098) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 114359544709146) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 15301640197) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 1022431474018287628) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 7231970454783723536440) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 837765197128482862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584825526706189451290) (lf 1135039058096914544) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048137830297584074776) (lf 12751495230) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227913)) (node (node (lf 855771900802154638) (lf 131950455947348) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840311491) (lf 8265069182209072152622) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 104463134605326) (lf 1876195) (lf 1876195)) (lf 3195205))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 125356808634426) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 91270471270436) (lf 16980517101) (lf 16980517101))) (node (node (lf 113810124972175) (lf 10604306476) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740181) (lf 1008901984646594606) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076883) (lf 1022425977131155478) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980582645) (lf 118759872987196) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 1008905279020367916) (lf 68723570810925) (lf 68723570810925)) (node (lf 14765670602) (lf 1859678) (lf 14765670602) (lf 14765670602)) (lf 3227925)) (node (node (lf 1008894837821472912) (lf 1080989263820882020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7896134315035445444742) (lf 7896044232040197341236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7969732111551181389844) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 598041) (lf 138547525812229) (lf 598041) (lf 598041)) (node (lf 131403519221903) (lf 125358150811726) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1008923970718318676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 8117450188125295378468) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 98959536521221) (lf 3288473613) (lf 3288473613)) (node (lf 3825623079) (lf 1080966175754420282) (lf 3825623079) (lf 3825623079)) (node (lf 1761367) (lf 15235022880) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 114362497499206) (lf 16712130777) (lf 16712130777))) (node (node (lf 12416393367) (lf 918836587491065914) (lf 12416393367) (lf 12416393367)) (node (lf 12819341497) (lf 113255335444524) (lf 12819341497) (lf 12819341497)) (node (lf 138553499295948) (lf 90169349013516) (lf 138553499295948) (lf 138553499295948)) (lf 3244321)) (node (node (lf 1026913085091496068) (lf 1294420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 1035926877187506228) (lf 14564270277) (lf 14564270277)) (node (lf 16711999689) (lf 855765299369590804) (lf 16711999689) (lf 16711999689)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 16912449580) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 927843783457488954) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 7674701301061115166742) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 13825064965) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849681) (lf 131956428636256) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 9150666042126304673878) (lf 132505178595533) (lf 132505178595533)) (node (lf 958515) (lf 101166881374256) (lf 958515) (lf 958515))) (node (node (lf 5570256915) (lf 125353251864620) (lf 5570256915) (lf 5570256915)) (node (lf 12416622745) (lf 1008923974879150166) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 15235153968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636487262)) (node (node (lf 88521357615247) (lf 1117004866700378188) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 8855247898978539700270) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 82472901722126) (lf 123709890961617) (lf 123709890961617)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 117659824472116) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 9150593969139103825978) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 96767761055776) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 15436128358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 113260301500460) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 1022425976594284558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 7674701319752812838968) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 963865986695086126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 927837185984806956) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509721) (lf 1022435875957178438) (lf 123709622509721) (lf 123709622509721)) (lf 3178765)) (node (node (lf 1297089471455625232) (lf 138546787287047) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 8265105211006091182126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 138550948364346) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104534087) (lf 9298185946023162839116) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980484301) (lf 7231952429390097743908) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 102265185673274) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447573) (lf 1116988375703683118) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 15234940950) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 882809986878046270) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 98961684070407) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 927843783054671916) (lf 16980091061) (lf 16980091061)) (node (lf 14094516378) (lf 5903624713299868942348) (lf 14094516378) (lf 14094516378)) (lf 3162391)) (node (node (lf 12013838499) (lf 1135033558861054054) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 918833285667848244) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 91269397528596) (lf 16040911047) (lf 16040911047)) (lf 3342673))) (node (node (node (lf 1253511) (lf 1294471) (lf 1253511) (lf 1253511)) (node (lf 131404458745999) (lf 138552290541646) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1035951066443415636) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 11006623780) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 102263507337260) (lf 5436219409) (lf 5436219409)) (node (lf 4228276263) (lf 963882481047224396) (lf 4228276263) (lf 4228276263)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641107641) (lf 120960238452816) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877013) (lf 102263507550266) (lf 14563877013) (lf 14563877013)) (node (lf 12819308705) (lf 117653516222508) (lf 12819308705) (lf 12819308705)) (node (lf 6376054863) (lf 96766418878476) (lf 6376054863) (lf 6376054863)) (lf 3375405)) (node (node (lf 1368103) (lf 15436333158) (lf 1368103) (lf 1368103)) (node (lf 1777865) (lf 8265105214304626065460) (lf 1777865) (lf 1777865)) (node (lf 16175112361) (lf 120956211920916) (lf 16175112361) (lf 16175112361)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 1384615) (lf 113261375242286) (lf 1384615) (lf 1384615)) (node (lf 51132458639373) (lf 9150512904345811009594) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355938164704931299370) (lf 120956346138646) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403029131) (lf 1089620) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9298240000213807661152) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666395640378834994) (lf 104465416306736) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 14161191059) (lf 131948911886341) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 1135024764445753430) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348821) (lf 12348842040) (lf 53332287348821) (lf 53332287348821)) (lf 210014103650366)) (node (node (lf 105014166282383) (lf 1026933971449659397) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 7896044228741662457902) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844560) (lf 7010501416418004992014) (lf 123709823844560) (lf 123709823844560)) (lf 3309881))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 131953475846196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 9150512914241415659596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 7231979448788838760480) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 16107233392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 125354929586220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 107764488110136) (lf 8121131061) (lf 8121131061))) (node (node (lf 98966248267908) (lf 1026916381478387758) (lf 98966248267908) (lf 98966248267908)) (node (lf 855787295844221082) (lf 1026916379263352876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930329) (lf 124808529166416) (lf 136904298930329) (lf 136904298930329)) (lf 3326221)) (node (node (lf 1297089471455625232) (lf 1135024762163740677) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 9298167915131978907694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604253569890156580) (lf 6789077440436839301140) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342663))) (node (node (node (lf 598023) (lf 3506559) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 123158993305676) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1080977167783460942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7969840206738331500580) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842271574581174406) (lf 123155906617440) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915996881045) (lf 1008905283181477940) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 15234973722) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 114361960628286) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 1008905281637974068) (lf 2214797333) (lf 2214797333)) (node (lf 516155) (lf 1135009369000722476) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 82472767504396) (lf 68725987057741) (lf 68725987057741)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 1135043453861691397) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 8486421107193269551156) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (lf 3359063))) (node (node (node (lf 1253509) (lf 11678031918) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 15435874388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 1080989262411497556) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171728) (lf 7674674288259443916838) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026940559) (lf 112159246352428) (lf 14026940559) (lf 14026940559)) (node (lf 1396149973103820838) (lf 1135019266887614540) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 12617996333166656897094) (lf 855775195309785126) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1711436585663037532) (lf 14764720220) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7969822190145161576596) (lf 1026922976333217797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685025441) (lf 131948912214060) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051153) (lf 855760901323079692) (lf 53332690051153) (lf 53332690051153)) (lf 3506477)) (node (node (lf 127005338427555) (lf 11677319212) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 8855446060660679245876) (lf 13758980291) (lf 13758980291)) (node (lf 16712081577) (lf 87970996813846) (lf 16712081577) (lf 16712081577)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 125356003328046) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1080966172667183162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 7010591495007622332442) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 136354877866086) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 1022407284762116108) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 972874282844225584) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 138546786959365) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 1135030262003892320) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769429) (lf 1022435875286089788) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 105014031999119) (lf 125351037140997) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 7600977388355065577518) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709555343520) (lf 96766553096206) (lf 123709555343520) (lf 123709555343520)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1080976068271833164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 118757993938976) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 16912449541) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568007182266614972436) (lf 918829992099020846) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134467) (lf 1022420479438716948) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 104466221613116) (lf 7852564565) (lf 7852564565))) (node (node (lf 118208171548823) (lf 1135002771930857477) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 918833285130780716) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 14496325720) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260687)) (node (node (lf 123705863954577) (lf 1135030259721961477) (lf 123705863954577) (lf 123705863954577)) (node (lf 118211393151171) (lf 9298194936729743179822) (lf 118211393151171) (lf 118211393151171)) (node (lf 16443547813) (lf 6789122476433113088020) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 598021) (lf 9060384773) (lf 598021) (lf 598021)) (node (lf 91277957943849737030778894) (lf 138552156323916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 9298185947122674466894) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 7674701308757696561188) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 138549069316101) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 102265185271866) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1022418281220735008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716307144792) (lf 12751454270) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5972959257) (lf 1116991672560844852) (lf 5972959257) (lf 5972959257)) (node (lf 12819325087) (lf 1008918473160097836) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 7674566187574735667212) (lf 15101305037) (lf 15101305037)) (lf 3244315)) (node (node (lf 88255274414891845003001860) (lf 12080889908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 8855364995867386429492) (lf 14027399367) (lf 14027399367)) (node (lf 15504023721) (lf 103364025614356) (lf 15504023721) (lf 15504023721)) (lf 3227993))) (node (node (node (lf 1384593) (lf 12080701492) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1135033558256894036) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 103365233573926) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879587985) (lf 5637505031) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1026933975342153806) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (lf 14020088509751603462204)) (node (node (lf 102815008776339) (lf 1135009369000722437) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222547104) (lf 1026943867054456876) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332689952801) (lf 114358605185036) (lf 53332689952801) (lf 53332689952801)) (lf 3457327)) (node (node (lf 1035923583082487942) (lf 13825065004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695947) (lf 8855473082258443518004) (lf 1695947) (lf 1695947)) (node (lf 1117019166727536808) (lf 91269531746326) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 15435874348) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 8855355991966666555450) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 101165136543766) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 13690830853) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298454544) (lf 8855446079352376918102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 114360350015526) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 123151745122311) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 126454441230420) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068102) (lf 1022435874480783408) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 139104597278908)) (node (node (lf 12550627467) (lf 1026932874152804428) (lf 12550627467) (lf 12550627467)) (node (lf 5570601027) (lf 1135033558256893996) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517712) (lf 81373390077966) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 9298122885732774887482) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 7231862355198526914592) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 15301910628) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 98966650126380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353681) (lf 15234859020) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 103366441533496) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 918829990421299246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584834533905444192282) (lf 810743593928343596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048137830297449857048) (lf 1022425980218163268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260681)) (node (node (lf 855771350710796430) (lf 136347495596037) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 918844288368394372) (lf 9298086850338686091310) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 107761669537806) (lf 1892579) (lf 1892579)) (lf 3227973))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 9150593979034708475980) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 7231916400593078714404) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198713999) (lf 95668115906606) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 1026916383156109358) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369477) (lf 1022431474689376278) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114405) (lf 120958896275516) (lf 16712114405) (lf 16712114405))) (node (node (lf 963857191877664902) (lf 918833289090400308) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107381) (lf 1035926877187244076) (lf 12685107381) (lf 12685107381)) (node (lf 14765670554) (lf 5903597691702104670220) (lf 14765670554) (lf 14765670554)) (lf 3277077)) (node (node (lf 2617548835) (lf 1117018060839911524) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1612349146651181126) (lf 8117306064141126238228) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3211601))) (node (node (node (lf 79791760605869320014184452) (lf 1294341) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 126457662455886) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656526) (lf 1080981565829988436) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194319) (lf 107763145932836) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 98964972404780) (lf 5435957261) (lf 5435957261)) (node (lf 4228325415) (lf 1135009371282964538) (lf 4228325415) (lf 4228325415)) (node (lf 52232775721043) (lf 1022408385884373028) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905775325369) (lf 13288325190) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877015) (lf 927843783054671877) (lf 14563877015) (lf 14563877015)) (node (lf 12819341489) (lf 1008919572671741996) (lf 12819341489) (lf 12819341489)) (node (lf 53332690001999) (lf 7010510422517748121612) (lf 53332690001999) (lf 53332690001999)) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 14362591318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646789) (lf 1080962874132299828) (lf 1646789) (lf 1646789)) (node (lf 16711999657) (lf 104463537258516) (lf 16711999657) (lf 16711999657)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 98967723868206) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 8265069188806141919290) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 8117423158830949711894) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 13825515598) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 136354475212896) (lf 16174686377) (lf 16174686377)) (node (lf 114912858316945) (lf 8486529217773582450784) (lf 114912858316945) (lf 114912858316945)) (node (lf 811091) (lf 7231970450385677025328) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 126452763508780) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 1026938373388664918) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270018969750) (lf 846777891659677752) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 25636487230)) (node (node (lf 105014166282395) (lf 1117004866834595916) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 7527109347266800336942) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 84671925010446) (lf 123709890961569) (lf 123709890961569)) (lf 3211577))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 8855464078357723643962) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 7231952427191074488352) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 29140480991253) (lf 10603888684) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966672) (lf 1022431474152505358) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389599349) (lf 8117423177522647384120) (lf 8389599349) (lf 8389599349))) (node (node (lf 83572884127876) (lf 963865986829303854) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 95663149137964) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043081) (lf 124807858077766) (lf 136903762043081) (lf 136903762043081)) (lf 3195149)) (node (node (lf 158336117121048) (lf 138547525812308) (lf 158336117121048) (lf 158336117121048)) (node (lf 1026932878649892996) (lf 8412724199592309817390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134604257418382426180) (lf 120955809267726) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211591))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 113263388508236) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9298239989218691383372) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 7969822192339821985828) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 112160789856261) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859493557) (lf 1135002774213197870) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076869) (lf 1022405086678351898) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 107764890763326) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 98965106884660) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 1008908577555300396) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 6051198665889813790732) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 11476983971) (lf 1135039055815114757) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 7896125296833490157620) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 6936768486617095995412) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 1384583) (lf 360453) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 14362001492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 1080987063388209236) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 7010555472807673069606) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 112155286667269) (lf 9731956877) (lf 9731956877)) (node (lf 4228276247) (lf 1008918477321011276) (lf 4228276247) (lf 4228276247)) (node (lf 52232641470535) (lf 1022431475628900388) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711884985) (lf 13959413840) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416458905) (lf 963872580610506757) (lf 12416458905) (lf 12416458905)) (node (lf 12819243169) (lf 123151745450028) (lf 12819243169) (lf 12819243169)) (node (lf 1576312652513853518) (lf 7010591487311040937996) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3391789)) (node (node (lf 3154436131) (lf 16107421808) (lf 3154436131) (lf 3154436131)) (node (lf 1663051) (lf 8855401024664405458996) (lf 1663051) (lf 1663051)) (node (lf 16711983305) (lf 9932881940) (lf 16711983305) (lf 16711983305)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 11677630510) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 9298086856935755857978) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 10067099670) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 1106004) (lf 11476770955) (lf 11476770955)) (node (lf 434227) (lf 136354743648356) (lf 434227) (lf 434227)) (node (lf 123709085573265) (lf 8855473108646722584676) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 107763951239216) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 131950321729580) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1026943870946803808) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882133) (lf 15235219512) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 87421577519247) (lf 1135020364117164037) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 8264979110216524578862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 90169483231246) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359035))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 136351522422836) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 9298086866831360507980) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 104464342564896) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159649513604) (lf 16643981317) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538661720085) (lf 131951999451180) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 1022407285298987028) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 114361557975096) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1026916381612605486) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1080959575597105196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117015867454570696) (lf 15235416144) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162383)) (node (node (lf 10805829785) (lf 1026943869269082208) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 8486529190285791756334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 7010438369321756573716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437))) (node (node (node (lf 139269) (lf 3539327) (lf 139269) (lf 139269)) (node (lf 34637770711055) (lf 125358016593996) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1135020364117213262) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 103365099356196) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574514024582) (lf 125354929586181) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936804533563976614036) (lf 1135006072748081204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 1022407286104293408) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 972881979425620030) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 927853678659469356) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556749) (lf 6493947545257412608012) (lf 68725718556749) (lf 68725718556749)) (lf 3326231)) (node (node (lf 1351717) (lf 1135043454465704056) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 927840484922605620) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 7010591491709087449108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599))) (node (node (node (lf 1384581) (lf 11678048302) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 16107044948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1117018059967332436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662171696) (lf 8117396146029278461990) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805715085) (lf 113254932512775) (lf 10805715085) (lf 10805715085)) (node (lf 1396149973103820822) (lf 113260301549646) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 12617996333166656897046) (lf 1022425978204897318) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1711436585663037500)) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 12416589985) (lf 138546787287084) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051105) (lf 104463000387596) (lf 53332690051105) (lf 53332690051105)) (lf 3522861)) (node (node (lf 783718705347707014) (lf 12080021548) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679563) (lf 9298167918430513791028) (lf 1679563) (lf 1679563)) (node (lf 1117024664420122824) (lf 7010501420816051503126) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1450153) (lf 131953073193006) (lf 1450153) (lf 1450153)) (node (lf 100344827939109294114897932) (lf 1135009369000935482) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958115) (lf 103364428267546) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 15033475168) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 138553901154406) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1022418279878557708) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 118759067680816) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 138547391594540) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 1035953269224816740) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865737) (lf 12617277500) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 720663361889681550) (lf 125353251864660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926090784102505085681668) (lf 8265060175009817395246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 7010591488410552565774) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522875))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 12482936890) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1135019264605585484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 120957017227296) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593089371192508422) (lf 16912523388) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025196665124454420) (lf 927837191353778222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 15234924564) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 107764756545596) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 1135002772535476270) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064504365) (lf 927840484519739436) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454455960) (lf 15235481688) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3326223)) (node (node (lf 15100813471) (lf 1135030260460388448) (lf 15100813471) (lf 15100813471)) (node (lf 127007486173379) (lf 9298239972726016966702) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369543845) (lf 87970862596116) (lf 15369543845) (lf 15369543845)) (lf 3440975))) (node (node (node (lf 204817) (lf 8926167047) (lf 204817) (lf 204817)) (node (lf 97318524510375) (lf 13825114190) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 9298194954321929224270) (lf 113813078204559) (lf 113813078204559)) (node (lf 909391) (lf 855774095462613028) (lf 909391) (lf 909391))) (node (node (lf 3288473615) (lf 138549069406332) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 963872585442574394) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1022420480244023328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206716307144760) (lf 114362363281476) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 5973155865) (lf 1135006070465789957) (lf 5973155865) (lf 5973155865)) (node (lf 12819226783) (lf 1035940071326973996) (lf 12819226783) (lf 12819226783)) (node (lf 16980386013) (lf 87970325725196) (lf 16980386013) (lf 16980386013)) (lf 3277083)) (node (node (lf 99517145063587) (lf 12483543098) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270279) (lf 963869282075836468) (lf 14564270279) (lf 14564270279)) (node (lf 16712081639) (lf 7231979442191768993812) (lf 16712081639) (lf 16712081639)) (lf 3277145))) (node (node (node (lf 1646737) (lf 12482723845) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 125358687682646) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 7231979452087373643814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 9060384812) (lf 14027071633) (lf 14027071633)) (node (lf 3825639465) (lf 1117005967889727566) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 1022420481317765168) (lf 119311441649815) (lf 119311441649815)) (lf 139104664395965)) (node (node (lf 10671579283) (lf 1135009369605242938) (lf 10671579283) (lf 10671579283)) (node (lf 104465954111648) (lf 1035951066443415596) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800657) (lf 118756651761676) (lf 53332555800657) (lf 53332555800657)) (lf 3309873)) (node (node (lf 1035923583015338118) (lf 688172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 7600977394952135344186) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664419893416) (lf 8117360108436166410262) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 16107044908) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688581) (lf 9150503897146556252218) (lf 51132458688581) (lf 51132458688581)) (node (lf 892971) (lf 103364159832086) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 13691297868) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 125359358771296) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 9150593984532266614870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 11140841510) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 123154362794028) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 131951999451220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 972895731106496662) (lf 1022438073504071728) (lf 972895731106496662) (lf 972895731106496662)) (lf 139104060407996)) (node (node (lf 837756402512576650) (lf 1080976068271767557) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033746499) (lf 1135039055815114796) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 6124994650483552600078) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 113261777895476) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 8412724206189379584058) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 91270202834976) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 15301927012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 102265185058860) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 1022405085873045518) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1728691) (lf 7231979461982978293816) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840614172431630340) (lf 927837189676056622) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559987) (lf 837765192095219756) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622509769) (lf 15235317828) (lf 123709622509769) (lf 123709622509769)) (lf 3293449)) (node (node (lf 1318945) (lf 136348368306260) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1080959575597416494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 108861181181966) (lf 1859779) (lf 1859779)) (lf 3260741))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 131953878499386) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 9298167931624653324364) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 96768029491236) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 95668115922990) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 1035923582410866734) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1022435872735952918) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 12617236540) (lf 16712114357) (lf 16712114357))) (node (node (lf 963857191810515078) (lf 927840488210939956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091067) (lf 1080962874132037676) (lf 16980091067) (lf 16980091067)) (node (lf 14765605018) (lf 6493893502061884063756) (lf 14765605018) (lf 14765605018)) (lf 3293461)) (node (node (lf 11208532131) (lf 1135032458745249797) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8855274923874838855732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1612349146651181094) (lf 90169885884436) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3244369))) (node (node (node (lf 1106053) (lf 1294469) (lf 1106053) (lf 1106053)) (node (lf 105015105872015) (lf 131955220676686) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 1135024762163740756) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194287) (lf 114360215797796) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 98965106622508) (lf 3288604689) (lf 3288604689)) (node (lf 4228325399) (lf 927853684028194892) (lf 4228325399) (lf 4228325399)) (node (lf 52232775721031) (lf 1022418281489170468) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114393) (lf 118761215164496) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805780629) (lf 927843786745823290) (lf 10805780629) (lf 10805780629)) (node (lf 12819341473) (lf 1080977167783411756) (lf 12819341473) (lf 12819341473)) (node (lf 6510338135) (lf 7674638245168773726220) (lf 6510338135) (lf 6510338135)) (lf 3326241)) (node (node (lf 1026919682161262724) (lf 15033679968) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335817) (lf 1116991671688134708) (lf 14564335817) (lf 14564335817)) (node (lf 16712081637) (lf 107762072190996) (lf 16712081637) (lf 16712081637)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 102266258800686) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 8412643141396086767674) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 104463671476246) (lf 811051) (lf 811051))) (node (node (lf 5033385995) (lf 13825531982) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 138553498501216) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 8855473106447699329120) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 103365904662576) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 126450682658823) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 1035945572643422294) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108003719927611542) (lf 1022420481854636088) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 25636356158)) (node (node (lf 88521357582479) (lf 1135019264605519877) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 7600896323561772761134) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 6493974567954688507918) (lf 123709890896033) (lf 123709890896033)) (lf 3227961))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 125356405981236) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 9298185936127558189114) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 101165807632416) (lf 8389533805) (lf 8389533805))) (node (node (lf 112709673787531) (lf 16107044869) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 117658348077100) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906933904) (lf 1022438071222370318) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131109) (lf 855785090578890808) (lf 8121131109) (lf 8121131109))) (node (node (lf 810731505810817156) (lf 1008901982968873006) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 963865983540641836) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 15235334214) (lf 136903762043033) (lf 136903762043033)) (lf 3244301)) (node (node (lf 158336117121040) (lf 1026938369496236037) (lf 158336117121040) (lf 158336117121040)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426148) (lf 9530228750) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227975))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 13690896460) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 9298276018015710412876) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 101166076067876) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600770206283894702214) (lf 10603888645) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 918833290633904180) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 1022420479841370138) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982748852) (lf 108864402407486) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3825410071) (lf 963869285229969460) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 1026922976333217836) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 7010429357724455305228) (lf 53332555767885) (lf 53332555767885)) (lf 3227927)) (node (node (lf 12013854883) (lf 1135039056419192944) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 8265060178308352278580) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 7010555462912068419604) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 1646727) (lf 1089580) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 15033172052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 1135030259721961556) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317645164718) (lf 96768163708966) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715087) (lf 112159112134700) (lf 10805715087) (lf 10805715087)) (node (lf 3422871575) (lf 1035940075085283404) (lf 3422871575) (lf 3422871575)) (node (lf 52232641470487) (lf 15235055652) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 120960775323736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942553) (lf 963872583764852794) (lf 14563942553) (lf 14563942553)) (node (lf 12685090993) (lf 125351037141036) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (lf 3440941)) (node (node (lf 6912598055) (lf 16644292728) (lf 6912598055) (lf 6912598055)) (node (lf 5302231115) (lf 8412724202890844700724) (lf 5302231115) (lf 5302231115)) (node (lf 16711983273) (lf 84672461881366) (lf 16711983273) (lf 16711983273)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 1008908577555513402) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941731) (lf 87971265249306) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 14362001413) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 9298194966416557129828) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 108863462883376) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 131950455947308) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424494424216) (lf 1080987066475348064) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769431) (lf 1022424880169648188) (lf 66526963769431) (lf 66526963769431)) (lf 3416479)) (node (node (lf 105014032031895) (lf 117653516222469) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 8412553062806469427246) (lf 1613893) (lf 1613893)) (node (lf 123709823844512) (lf 91268994875406) (lf 123709823844512) (lf 123709823844512)) (lf 3391803))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 138550545711156) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 963882476215369804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 107762877497376) (lf 7315693645) (lf 7315693645))) (node (node (lf 112159850864772) (lf 16644087928) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025198314593337380) (lf 138549069316140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933443) (lf 1022413882368851988) (lf 5704933443) (lf 5704933443)) (node (lf 8389566549) (lf 120958627840056) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777027746147745798) (lf 1035923580733145134) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846779546229620890) (lf 1135002771930857516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008925627905540248) (lf 118753900347480) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211535)) (node (node (lf 123705863954585) (lf 1026943869403299936) (lf 123705863954585) (lf 123705863954585)) (node (lf 127007486189767) (lf 9298185929530488422446) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 82473304375316) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 204805) (lf 95666571689989) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169894) (lf 131955086458956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 8412724217184495861838) (lf 114912858300559) (lf 114912858300559)) (node (lf 909415) (lf 7231979450987862016036) (lf 909415) (lf 909415))) (node (node (lf 1187857) (lf 131951999451141) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 918836589168787514) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1022408385615937568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136356019618006) (lf 118760007204926) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 5972893717) (lf 1035926879268028468) (lf 5972893717) (lf 5972893717)) (node (lf 516143) (lf 112155823800364) (lf 516143) (lf 516143)) (node (lf 1567305453124878412) (lf 84671790792716) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3162395)) (node (node (lf 55528894308389) (lf 1294380) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 8265069185507607035956) (lf 5973352521) (lf 5973352521)) (node (lf 16175128805) (lf 7231952420594004721684) (lf 16175128805) (lf 16175128805)) (lf 3178841))) (node (node (node (lf 1646725) (lf 12080021509) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 16643981396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1135032458745249876) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 101166210285606) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 5637505029) (lf 11879456909) (lf 11879456909)) (node (lf 1396146674166186006) (lf 963883580558852174) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 119311441748167) (lf 1022438072832983078) (lf 119311441748167) (lf 119311441748167)) (lf 1711436585662906428)) (node (node (lf 1270046982567772170) (lf 1035930177802911802) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 104466222612656) (lf 1008923970718318636) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018385) (lf 107761535320076) (lf 53332690018385) (lf 53332690018385)) (lf 3408175)) (node (node (lf 8486285992611741450374) (lf 12482723884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 8855464075059188760628) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664420122792) (lf 7674593214670058078230) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 1515689) (lf 136351119769646) (lf 1515689) (lf 1515689)) (node (lf 114912724082885) (lf 8412679170193105797178) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 7674701303260138422298) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 15033171975) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 136355548954736) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 1022420478901846028) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 120958090969136) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 810743599364210734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 1117019162029260902) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103971162662587912732344344) (lf 15235252284) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178761)) (node (node (lf 855771900802187414) (lf 131948912214021) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926681079912863791333380) (lf 8412634127599762243630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 101164599672846) (lf 827491) (lf 827491)) (lf 3350935))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 59927477755949) (lf 117660227125306) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707854107422429315212) (lf 8265105227498765598796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 10738188320) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431691) (lf 16912449543) (lf 113809185431691) (lf 113809185431691)) (node (lf 103916265447603) (lf 95668115505198) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 1022405086409916438) (lf 1728707) (lf 1728707)) (node (lf 7852433461) (lf 108864268189756) (lf 7852433461) (lf 7852433461))) (node (node (lf 711652314142883974) (lf 1135002772669693998) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860085) (lf 98961684070444) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832787611) (lf 15235514460) (lf 14832787611) (lf 14832787611)) (lf 3178773)) (node (node (lf 15100813465) (lf 1035953267547095140) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 7527109350565335220276) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 6936714443421567451156) (lf 130307497435301) (lf 130307497435301)) (lf 3457359))) (node (node (node (lf 335889) (lf 117656804573189) (lf 335889) (lf 335889)) (node (lf 97318524510351) (lf 117661569302606) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 9150666037728258162766) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 909359) (lf 104464611000356) (lf 909359) (lf 909359))) (node (node (lf 5435957263) (lf 95666437472300) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 1008908581716361274) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 1022431475360464928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988130136120) (lf 120959433146436) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 10268893333) (lf 10268893333)) (node (lf 105015911243935) (lf 1080976068271767596) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 7010501415318493364236) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 125906229436579) (lf 13691502668) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 1008905279020630068) (lf 1646791) (lf 1646791)) (node (lf 16175128777) (lf 7305766418486741418004) (lf 16175128777) (lf 16175128777)) (lf 3342681))) (node (node (node (lf 1384601) (lf 12483338298) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 126458199326806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 1135039055815114836) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177905) (lf 7674701309857208188966) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027202705) (lf 117656670355500) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1135020366399242318) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (lf 139104127525053)) (node (node (lf 10671579275) (lf 112159112200268) (lf 10671579275) (lf 10671579275)) (node (lf 103366442483872) (lf 1080987063388209196) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555800609) (lf 120955675049996) (lf 53332555800609) (lf 53332555800609)) (lf 3375413)) (node (node (lf 1384489) (lf 14362001452) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 918836584202731578) (lf 1663171) (lf 1663171)) (node (lf 1117024664285675688) (lf 96767089967126) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p35223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x390473c8d651b9208ec1598e6d06de39c2264c63d03b20a5435c806700ea005c0fa803d21020d5c26482b705ca390a264c59f0f061e1440d87a10ff2211c41385b50df61a4c2648928a10300f472f477f8d6a18d42cf87f30efe20ec2da82bd09aa1bea83fc35b10cd41f635a907b8c6a1bd23c4c79910661e2417a50798b3e1fcc2d7477190361dc283bce551bb60acc7525075807200fc24e8440a0e7199424984669e1f089c78750718cca124c342506f83b2391a800c6f51f133e2480047bf90361efa38ec71d0f2941b67e086f48a4b13442925055807600f482a506b844e0d4418e506990aa3efa833c7f910361e0a832c1ef1c85418e12290618fee20cc3b7505f8b8e40b418e505d8c421a1282dc77b0f3541666ee82b31d4d3d3e7a78692a07f40fc032505790961e5418e48038a9e3c9a3dec80310661ef282ac30d05b5414e40d87f8817b010405e50518cae1712391c82b0e460192827c7cb03561e7c3b3504d8d6a18d42cf82db05b2075419d85af0dea412e3fb8833108141260b18084a08f13f40d15045a04e409437748378fae1d2e41b874aa08714cc042502582da4092177c2ef103f20fc40f8692a08306ac817d02f0e9d149629281250fb31f643a0c8390e8114961ea8524a07f40a439041b38ec606ca81ec105026d40ee0b2813e9f0306a4396cf810e5940e62528084a06f20cc3c450358d7a208641988210d251f6e41587daa0671d7c39ac8370e6940c60d587db205f20ac3b1502da00e1e6a815c7c5205320e4396502782de409607d8084a0470d0419f88e4a04303f4042501f869e0df24dbc72d10721d324dac9b5136e021280ecf110f0d406e3ed882b0f8d40660798084a02f05c40425015851e0a340425013844a0d0419050118cce09ca807c4b907260f0a806c3530e1d1f5641987d4a0171e843ce50098f16401e40d8804a00b15342a1500386a63e5a3dac59f0fe61ed42da824308394006424870c9fff3cfc41d4ffd9f5618a23dbc7b71ff720fc3f64f998b423e627fcc6570e153fde07880ce9feb188c35185489fe70ec42e24f339e660cc27f8c6430e053fbe1f884369fdb0f940424f2b8e0a1c1c34d8f2a9fd71d7c3abc8370ead3fa63b287258e4a019277ac627045e08c477a4fe78ec61e3e415878e8f271f9c3c94fe58ba217ea7f1c6670d09203640686129fbf15747ef86190e0d3f86333826e9fbf15743828fdd8d32150a7d7c6a705420a8c7d7854a9fb71adc5f347178e2e20f27ecc46f0ced1c7638e883b0de93f5e115835906693f5611586289fa7032c2324fc79f8e1f527e8c18508023cc47e7c231030a0cda7e6c07d0102070a3f7c65d0e211c6e38d87ee828f04540a34fcb8ca21c2a7dec51309e914e631e8fbd0e1514d629a80810a7114360c08f048a0f143434f85069f93197c1ab870c9f8f20cc4274fc587fa0fe40174fc38de63f062268fbf8cae1c322e4c5a10b913ef622686f89f7716942d481f69f733bfc3854fb78e3a201c30947738f761fc43b94fb585120dea7d9c4011f5d3ec605081831f5f0ffc01743f787ee0fcc0174fad9f3a213a7d5c5a70b5200ba7d4c56b0e153e9e42187b990361ee27d2c18106693e8e2b0864b0e0d3e8633a8f9f907a20fc40a47979df2204a3bbc6510e191c661158272889b3e24424425b8b421e5c3cd87170e321ddc400880d04b6172422686128ef31de47cec83310053e6e111827b04ad3bf677e86129f330ec42e44f9785320c727cac2271f270a6419244f3896a13ca7c8c18106713e3e25c85429f1b11ac3394f8b8972143a7c4c84b10751dee40d877a9f0f01340fa866b1ec11c9640887249f0b0e2c1e242df807a08340e381e485ab0b5434d82de9f071d047c0c8390ec13dfe25c85449efb03840d44111822604443544f7b85360cc2058c667016e02c43228097045a18a27bcc03b0d8e04ca7bbc6a10d4e14127b5c5d107be3daa2e9c5a50ba618a27bac1c703c50e46027839107e20f0a7b9c00d000213541ce4f6b809a3daa7b8c04d04220212095c10f02553dbe087816902553db61fa86289ed707e401683c69ed3013c1ef80849ecf0da47154f65807202c27b1c36b06ea3a4a7afc04d1ebd3d86106804d038e07e27afc1f9002e02123d5c8370f553d7624c80849eb7191c36487029eb30c4c18a80849eaf0fa40424f559ea61bec41d871d0f2a207418e860f0d253d4e30186071ea31a4c18e8f4f904220cc3cc4f4d821a04c27a5c0790a6d203e3dd86130e36203a7a4c4b50a2613ca7a3c66d08d13d160be817f005d3d0e25c8f070a963d061ff83c49e7f212c3ca4f3d85320c9479dcf130e193ce62b48eec895b3c7c2c244a7894e01f42564f378da61bba79ac3350666186c799c69b0e053cc6353854a9e5f0ce4796c627045e08c42fbc5f70a95162623685889e1b167c35e86391e193cae30d83309e530a6c16e4f278a261612792c74f10561ce2791c3f50a913c8618682d89e3f3be43f54f1d8d861c1278dc4b91e330fec2a14f1787f6152a78ac6b90c7a0d0c37a4f13909a3c4641f87969e1f0a5c18e4f0d83b216d2785c46d0b093c2639a88370f853c1e1fd8f058972152a781c65f04463c063868eff8c26213477ec83f10113bee356863b0de93be642588489def1c6c4294ef58a9217de25f84c1005d17d62fa80830bed) (ReplayFast.packedGroup 6 0x11c1d943b5808e0ed23b6c83f0ed91fc641f87f48e4f212c39347d390961ffa3e4c84b0fa5004640880108f4f20443d3476990221da2398c8110e611cee408873a8f6320443e447af90221ec23d2c82b0f491d3e415874e8e8720ac3a147a190561eba3c2c7a10f091dd63d087748fa31fc43e847bb8fe21eea406c81b10191fde40d88188fd320cc418478190661e023e7c8330f9d1f9e41987f68f3f1e7c3f447e18f3e1f823d4c79f0f511f7e3cf87de8f971e7c3e547b38f3e1eca3bec7e70ef91b0641c86c08f4720e43d1475990721d62360c8290d811a4e413869290172094349472990461a4a393c81d0d25184e405861280cb1ca403247218e4e019238fc72100c91c5638f806480231c54008508790aa1c4a2e3c64f0b42171a2d7c59f0b5d16ce2cf85b28b63167c2d845b58b3e16d27a0c04f1e8111560278454a0af012482b503b809640ea7fbc0491fed232e24588ca8993191426450758c8a41d2807c04f201d3e1e1068f86a10b03dc7b24f85809e3e120a3c04b028d3ea632e8fa89eeb08347ba4f6f80763dba7b5c2131ed504ae01d812aa107024c7b241f5809a07d20fbc04d03ed07e602681f883fb01340fe43c7809e0f1a1e2c04f07890f0e02783c28793013c1e441fb809a07ea0f1c03d03c502d601c80b483a716a40e943958b4e0e52098c03b026104b601d812c81a3012406840d5809203522eac5a50ba93d3601d8f4c8283012c0a041438096050a0a2c04b0289034e02480d2819b012406640cf8092033a059c039016502de01c80b6825f00ec097413f809604fa099c03b0265078601e81e083d300f40f441e5807a07920f3c03d03cd0e9e01f83a6874b00fc1d243ab807e0eaa1d4c03f07510eb601f83ac8b83168c2e044578092115a424c03d10913eee0268fbaa10308f411c8d62a0ff0fec314507b819a026c834c09d0c510e4e1e385a707261aa282fc625046208bc3548ef7897612f4017452582ae00dc29247c18cae171a229c65d08a61c4c77b87c088af03cc22b905688ab11547a05057813a033a82ac049009a09c2821c63903b209126efcddf1f83013c2834c978b3e168464b4f5f9b4609447414e798da6142434c86ee9c8704ec2978e429777197c32b8bba9bbf1b4c2838ddf0a11390e36985070a120f6c6efc393078905ce37486e702e525de2989042921b05940b186ee919719941f88464909301b400f81e48ff3360c6f084471bbd1326332848b0d09112e33284970d09101e03b8075007a00ec0388073117a101c2ee84c908960cec73c877f861a0b52225c07700ea01c403984070512199c34285dd099222f42f3844b0d8e0c3482a82930d421a9c377877f0ff225d44df8807844a0d4c801879d8f3a1e8483447f98c7a01c403a807300ee3d7c14486670ff20894424831d06460d3c0ba880704dd212635a871c900f189c2a547f980ee01d4038807309920a2433387f904ea09bc1be86270b22070c402c18b0a951fe61ae88ca8eff179c48688eb12161ad43bf444b80ee01d40388073080e177426488bd0bce201431e844b12ea25544df86b906a641b2225c07100ea01cc2ee80771ebe0a2433384c91f8209d4137822108960d4c721444b8d6a167c31e894112ee232c0ec8657052a032c2d7907912ce1fe4425881b0ffe201c424878320a2171c30982b708960b943894fc18d6a18f42ee834f06ba3f044654ffb9df21fca721c63d0d6a390c7e0cfc120da255a7e0c22503b20a5c82b90789c8700f47fd8940900b01dc03a807100e6101c2ee84c9117a239448688eb0d721dfe1a98fc10bce41ec48544c98512199c11583591ebe09ba203c8bd0bce00ec01e84c90efe1b1c186905505aa0a4c19d85dd100a22ac1a984069157237c1a888ea900b390c2038225063a1e6c40d880510e622ac4df88098b422022455c59f1156202632d907e880f18f401c803f12ea248c4bb859f0d6a088c0f7865b0b8e1ffc400884b107e1fcc41d8809080e16b2721c90d11be23ac2d0865b03de089c82f477f917a13242f38e790efe247c4aa89410c6a1ad4738477f917a132473c85e70d72390c31e877f126625d4738c3551ce11dfe45e84c91cf21dfc72181d92106248c1a99080a1070d5c84144078df6184c2a683ed080e10fc4b15083807a3fee0ec8e5e9c87237c1ab8e42907b3fec41e4795837a0df23bfc8bd099239e42f3834f0bba1dfc48f89551282255c2cf822705321e5418e477f917a132473c85dd069e179c3bf893312ea26fc78790658b421e560f7865b0f36206c40285c68eff22f42648e7921060a541a781d920ca248c112831d0f2a212c3bf8928a0cb22f42648e792106076400b863d0d72019c03a81f5069e41947878795109641e2832c1d90bba00f48328976a1070d3c721c4c91c8541fe0f785c69cf3408c4a0834311d539c632f90009cdb258c2aa896a9c871ae42f388df11d6242c78786350e39359634c84f90ddd1de642588491f7d132626486c705364152264c06700ea005c0fa85dd007a00e42f3907f09921de41a1891f12ae0d5c0f78e41048635923bcc03b007a237c472890d06ae07bc72082b51b9113260338075002e07d401c803d10de132448f895512ae197c11183570b3e07bc7208d650476171c3bc82568993019c03a801703ea00ec01c803d099224cc4df835703de)) (q (ReplayFast.packedGroup 6 0x487e90f8a210c8e488a913c6510c62489623d8672a447487c89d8a20a443089418e521f8d6e285290ec6bf1429486e325913aa43308944f9521784f219d28fcc65123f21c3290ac1bd0b313fbe2448feea4270ffc1d35211872e10fa907c34f0e19483635082d6a41748044285209853648227e7c3f51f9e10fc21b80f91ec9482679482d702d204b2903c7f1102945ee8bd884ea40b16bc36e92038fe220ba900c7f70ce947fe35c833f0de947f60ba8324a3f712e435451f98f2e19ca8fbc55123eb1adc37951f3a07647c608b811923df1b9c37186a8827300a4011813922c947b608891daa3d7050c8f4c119022e1aa28f3c09101da3d928f2c3b323c71ecc39e51e1845207cc335826ea3bf059427e8140a3bb185430f843a8883110430c8438884b10d42128628a09f03a48278480a3b7059c09651d982c6084418b51d78062039438a51d58abe0d328e9c16d01de3fb28e8c58b0d09473e36685c088cf1ecc3aa446188c2119a8e6c5831de11ea61ce87a90e65472e07f84b0a33f02348cf916aa393185430f843ca38f020c03d84aea38b045481d51c3a2b604b429e86c7022146163179184a3833a842bd8e98a37f1b2c38451bd884210bc31451bb841200d4021814f0e4946e610f83eb0dda17fa8dbc5bd075146d608d86a8a367041409251b1824a454c40e51af8b1614da8d6c20d03e946ae27e8142a353138c29b51a7821e04b28d2c6ed062d468e2948142a293452409251a1820e04928cfd1970155467604980b2a3370e2c41c85d90751466604480bd0152465e8148736a32b048c8a98136a32704240bc81370e9e1d6a395c1790eae1caa8c8c09101da033a8c7cef90e193c06780918d8d1e462e38691899e260c728c3c21503c946167d086f2a3071adc2a886f6a30305348b581090e721d3c09b4fed807e3fb28bfc5bd075945f625c8508a2f71fa436e51798d761af43578be6a2ef1abc36e8835105a414c77c85ad22eb180438651739e9e3c3a8b8c6df22df1c9c416516da09616b28b5c08d017945a62678124a2cf18f435b86f4a2cb3bdc2845163a13a3efa41cc3d9107145863f4884ea2bf00fc01c843aa2bb12d4540515b82d604ca8acc16f0a6e01f40e1515781ea02da8aac1610289454e3a0874ca2a303b405b514f8cbe1c4a8a6c295222d452e35686f6a15f1adc85751378c6e44da8a4c7310e8940ae81580aaa28f04540a05145982211b460251418d7e45045f2514383b21af42d751418d762fda89fc295104144f63658702a2771b2c1a58702a273076415b511d8c76447289bc39b0b69417e14d905f1ef544d619586a8a2673f1431451318de6113438751258a524492897c6d50d5143ae33490eaa2331ae431e9118a25b0244017512b8c7a1bca5dcc65f177144a63689120a24f0d6488951258da64482891c51509e9442614c9108a2431b1c18686eea23f057c09f511d8c7a2d7a88dcfad101140260f7880920120bca88cc3430df5445e2d08820907f198441f511584620cd2889c22b21cd44463f486dea21f180c3794c7d8d5a1adc63e510d8e4e20ea7f4cfe90351442e0f78e829f7b12d47de50998d5a4262884c295178d3c863638f20a20f0a6418f510582ca0512881c0f50875440603d807f03853ff60c28183065e3ff287fc6090e1543f614d82d8a1f7058409f50f9896a135a87bc29b0d5143d642687170de543ce31a86b50de543c604a8f64a0f70fd483d50ef891243b62ad8598a1d70f0422f50e98d6e144c3f68586a1cf0d147bd50e5871e0e92871c359216143863d087c68fdb1fb43f587171df2437e37990dd8c021c2a86dc5110db5436622686f4a1af072c0f050d58fa22112869c5351dcd43461c583c2a113154c84c846d211221123d1c56121510e7e3d1839ea19f084c0fa50cd875e117a865c39d0f520192864c6470d921c02863c7d31059431604c80cca1871c5c41750c1822a42fe0b1813ea17b12542cd50bb83823d6285cc21f0bf142de35786dca16b09cc13a822903f142ce0b4812ea16308ac198477d83b220c2390c09901a909fe390877d04fd3d0e31b8f42a15f18f437d4f678da601fc2978f670ddd42b636486472157157438050a98c961c02853c0991fed429604c80cea147186438050a189120fc422f509da13a214284fc2870506021284ed0071035426e2d684d70fa21fea84cc553212f18ec37950958c96157c3805093868e3d6a848c3fb0aba150a847c64b0e05423628b8ef0a11703f40e150898e361612793c5511e4d41ee2ad8542a0a3069c1be503d843a17e2812c115027d3e6e358851b0db50a06390877d05013e5631d85531f8512f62838505097a04fa7b3c6c50bf13d0e1cd85ac9e7b18d437d4e438a2e1b6a6b2c2270649212e10e85fc907f088c40644618c3e118241cc38b078d20ce28a86da90631af483c425b8cc2096a3dac6390f6920ae024907a905301ac72140b1807202c2413c04f1e8520961a98f3c8f8316843e048238d3e359240ec0432079206e2d090509033086c81248118caa3e6a3ffc3511f291fd61b58f668b5b167c2d641238066048a2e2c5a10b89076e01a81da873f00dc1cf439d806e0e721d0c037074102ae01880aa814f00c405340a9806202a2056c031015904de0218136824f00cc09340bb808202ea094c0330251049601981248767) (q (ReplayFast.packedGroup 6 0xe2c1ec83a4a6370f8c29b531981ca10340545317811602a298ac3cf07654c4e0a69041026d4c4610f8084a61f036420684492331451e0c49146a61b022406c80bca6170f741e15309822a050a815c19520554c1e27883b2a60b08647b44f259e4a45aa981c10f0401006e009801b01093de67bc812ca603044409652ff879e111424052fd882602a297dc07900fa14f297cc3e701fa12a297bc00b01514bd60978f799ef20442979c6d30da20f1a160c0470706432a0f2c2c103c90b4610f85fa858704bc16182d10d514bc624a8976a343054c8d052ef85963dba976c095012e18a2975c449017946de1f291b6a5d3095405d5295841a4a52973c76303514b9622380bca5c7094405d502b82ca451a241c3d301be1034044902b09054b863ae873101510eae35686f484c70e3c1d5425f84be098c31452df89d604da2ddc1070566048a16fc5bb05bd3d2e09287d90a3d08060b5812c83b701f47a541c5840207140ed51b1829604148d85153a2a60492002c7af0e4a00141d952dd895e12a4322843ea5b706ac7c181249eaf03fc7ab52d9806e0f5439252d787c2109c1d252d5811a02ea969c2d11b4946064ee8d0f86aa276265cc0db230132d665a8ce71a1e0ad465c52d181b632b2056c40d01ca02b2967c2b102aa048a966c08b014d461e2d185a9230d4b2e0b5853c997703ac06e8cac82bf057c086812c996b4b2c65d82af19694b2e15882b319d1140e1c18502a59303cc04892c7885a02ca651c0e101d2328a962c2cf19914b0e04880d0a58305c495fc3dd0a794af63a88136a577041c29252b9901a1e6c19151f98c5a47e295bc16702654ad60a884e9256704dc41b851e8a07139c28152b1821e04c2957c0d90e494ab639681aa9993168c2d48cc885030f5c14052ab804602ca954c14d026d0a060738280a54f1a743518508a54b0fac2fd52a18186119284dc6370736426a94dcd2709a234f28ecc5a30b4e0ea28d5d029014d438643c887b01093f964398875010936ae69e8d350b06338a6d2c169026534e62d185a500de01b42fc4d2d81f212a266dc56b15f133560bf817d1f55332610b81e49357336c66a82b31965252e6968d3909d6332242ec5a30b4a020403f85f88f4f03fc25746e98d921c22003c043000e362a281c3d70aee11141d990e109010e8630a861b04e5049e0e782a480a705948d5405182ca13f4004c3dd0a75001e28180471b4e4a840038da50b724a8a003cfe51b0a4a840238da7253613f46d58daf09c6140c0228d9709a22174003894b00120e842d582df1b2a0acc6cf86e923b1002602585790aee36446d4816101fa02147b8820d1b3e0acc6ca400789a2138c004800700a2014c15386cb024e26ac3a287490f4e1f7c1ce851f0806154c2b785631b593f9695080471b4e140c0228d971e9a1b1c36682131fc94a8e1c583a8a543011c1ef8da68743002402880530a3e0e8494fc7a70fb9140e0228d970426140a94ec3fb08c9140e94f8d9102c201146cb80471b4e32c494e81f90052073c0a185018a02140c354529f834e01146cb80471b4e32c494d85010a061aa48f481cf253a07e40fe807f041e084409f835d06f94a760238da7008a17446cb41b183621d843a08122a53701146cb80471ed6369a94cc21103f14a5e086815f02854a560e381e0a5270a841178330a523059c09750cfa19e1752947c2190b814a3609f850d02852e6e23d8475173544560c29114a5171abc2d6528981fa03fc1bd528781ee03fc21d510381fa440a942c645094203d421e468181de431233ec6810cfa18a2941cabd0ad22b0a940c04b0092069293fc87510e627641ad927d83023ebc797527b9e5a0cda93cc3f50ab6151a797c1811e5d3ebe3538faea4ef17c493ac5f3010949ce1cd922ea4df14a4369926f094a128c7ac86ef0d32177422a8504a4df187c30c859b0d0a06fc93752718e761d7289ec349227949be2f89014a1b343643854ff38b423fca936c6c31fe149ae3799269a1861b6a933c3c124ae143c2ea903b0426499601481f4a4c71b0c84a5245a48a19ca930c3af08d6117a92fc163028949763e9883aa4b7210c3fb86729f5f152c2008faea4b312e4282525787821b5428241b38e4606ca92ac50d0302189c19c525383020cca928c3f51e09493e0c08f16a47b0fec22f5235a0f228828bbd2030db5431e36d90c70b8941e683c923d0d86287c3658a0d142a1b2450d8fa314220e6c91a8a0f0aba3cac1a782ff22ed48d691e86cb141a157491a833d13e548d691e86cb141a0a5c3648a1b142a41e47d18a1107361a6490e89f3044a076492787f30b6541e691e86c914361b2c5068699243a0cec37e8347246a27cc5078639044a076483c924f9e7e0c8c926c1750a89492e386860d063949263c087e910420ae426386dea48f1b74922c7e9102d48f691e8a1d0c8642aa921c1b7248314ac2cd523da47a48fe2ae8704a47b1e8c5088631243a0cec85586190c8e1bfc4f98a1b068e283c112834b141a0a5c0ec923d0b5e12cc3f98f3f064605d42a4523d8b3e0a5c91dc1d90e5248e682985aea46f2034394523586960d1c5068297141d48ce8b0870ca46306ec85e522f8b5a1054916c7bb0ff50aae1558726a45708640f4522987ca0eb2911c2950e4d487690e8a1b0d76285290fc34b0e09487690f921d1419) (ReplayFast.packedGroup 6 0x3f663298fd8a8331224232541784560cd2219cf2d1f5e0cda211c423086618a2902c62d2409505697680b2a8271c9c3f9541187e23f4aa07c0f7016d50361f183a883bf077c017540ba7d24fbc1d2438d871a0e92a04d2ed2109501e03287cb0901501628a86dea807013c1df802ea80311ac22053ff8fa6204a9fec26f04da19b485253fb8142024c21e53f9809601240d153f7a63a0f7c94753f58d4e0cac2a44ff78b4618a41fd83f508020ffc7fb83a5252a17027fbc26f1fee09da9f9cf772076143a9f8c6c90c8e4fbc425528fa51e17f29f7c3e527d14fb67968faf06714fae06581a0a7d3170494781e0a7cf191433283f11196117c8f392a308753f4e3368fd286bf08ac1af8338a753024c05a45618ac24ea29f2c22705321e2e0f782f304ae1dec3c553cb9cbe090c6ba520d8d2a4832905d20b27964f5a9f1d0530fee16bc11c86748283058c0a052178cd6485c13740c38186118293dc18124f54f861fa86451ff93ece353829f1f66152a9efc5450a8e13049eec401005d3d7625f83ff0a85127e24f8f5ca7b70d044fe40118532089c42680111e220c929ecc66508c94f5e8bd8776a4171944316920b0eed4f563218b72a7a71af49e453d1897241ea9e7c6370c5a30ea9e6c37b06f209e417d9247a48e19d2910c33d279940e631c86bd2792480c8a14775a2c21dda1c4c775108d07b62519038821706f41ae837a811f0a5c19e922080232144427880d206e208404782f302160e240f680110eba05e29e6c297044a0c743cd87990ee21e0435e81d920860adc9e5c27905f60dda9e4c2ff0db94f1e31790f4a78b18bc800539782a64e5a94fc3d5253d4cbe0a9932ea5b7054c96d452182ae1482160c3cd05810b0e0b482c2800b011c0024393809e0e4a9d0c3d7274143e635b90f8a6270424989533d81be4cf2971c08d25c54f0e0a681aaa33f03648cf413980e604e288fc10d223d4636304918c9ecf02047b353bb85324eea810c04b204116ee0aa85baa6df10b49b7533f81be4cfa972c0df25c94bae06f92ea8b9b084c2e652df82a24b7a9acc3ff26b1466606c9198a3a7087c8e9519b87ca466a0f2c21703c9469610f91a4a657084c99552f98b224be2945c62d25153fce32c8ff2a78308540f1511d8c5e447240ec14b1039283e93f8a0ea74f03b49d353bf82ce469a003c041000d4a8e1ec92a2a58703b496151d987c64762868c3d921a111561ed84549f0f071c7c34f8587b23e127bac03d1ee94ef633680cb04ed3cee1a98f3b20054eee112835306393bfe2d08eff1f7d43d687a870ca7170a7c9c54f4b82ae3d2a37bd00b108e1bda9dcc6010c0e462a9dbc1811fad4ed61f5853ca02f086c80b53b3874e009c05953b187d21a0c9d7c21d0bfd1e1e40f878705e54eb607c80b6a7570f9c29d53a98c961c229d3c091232219b406650c5832a4e9c33690c4a74f065485253a5808605443914269845a09a483453a38a52141a8bfc3e522fd45a6083815722d14e862bb844909014e7e0ae8722a73b4cb4096539b81ee420a9ccc0f121893c2678484808007188431384688003000400181788e5b1cb47be539789aa4b6a9cac0f9085a46729c9c02107514e46369850e9eaf08747ab538f8142027c314538d81fe08743418290a66f03e499b538b853a00ba9c4c02d03c546b60e391aca70f0e2c96b538581e612a29c1c6450c514e062fb937f830600ba810c1612041407614c82f9203a0c7294fd29f07394df614e829f1f894dee32283f1119620ae12f80f1105543e62aa90f8882b0fbc20a53798d321a7c37748238a0e1b4c4118504a6ef169c2d286a30d3a141413ac3db078909b613a862104d94dd638286c30d9628d2374c6470dd14dce4268f11220d4dc614d83451e414dbe21780931fea4bb29b2d36526a2279a9b6c341148110e621c843d0c924a8a9b5c84320a616d29b2d35126ca15444f853698c5a16b29b3c0ef21494d969a889e2a6bf0a248085359804e00ac25f81870a914d4e07a9082a6a34d4c0de81b5037215349af936107ea4d442a186990d3e1a8c9ac91ed26ca22744508f2f14820d4c76b84cf1bc94d960de8a6e9e5f1a9c79753638d5a43629acc54d26c20fd47c7935902fe151a9b0ca6f0aaa294a9afc1bd151d4d761138824a6b314dc1f383e31eca11029a9d35926a54d6e77c8fa8a6b306f40da854f0aa2296c1fa854d26b2469c2a184b9150a144c2b38ef11bda14dc26a83e31dc14d662a6854f0aa2296c1fa8546a6a7153453c8553149e0fd49a9535782f24d563ab873ea6a74d442a38543030212e451e8a6d0ace0d4c76d5351831a151a9a7c3d30706111498351b3829646ca1c8c46110724c741c8866908c946d61d2931d071a117a08ec11d23694d36207934b81120364054534987064c529a3c44526294d162b9856ca68700dc1e98724a55b4ab4054534187ba021299fc08d25c94cf62079198a6771b9437581108fb30f6c22d83c28a4304943ec8520a6731ecc0325337885202ca99ac76503554b1e07c92c6a667022c98c533182de14f2997c08900c240a43a080a9073204922e6c5cd03ee199c2fe532d80463d9294fd29f0a3d46960b891a4a65717440fc532987ca0ea2993c3df078d4c9607a843101654c8e0b886ed07d614ea990c0f501653e0e0918f8303514c7e2238482a63b)))) (q (q (ReplayFast.packedGroup 6 0x48de09d81b529411a4e2cf87270d261fcc8058f43011e2d6a910cb8916862fbc5e782270c72167c1f792368d1b12e40588a4106a6549c321913b0db2544ca9f85d70bbe0a340f4923b0d1a4d645eb8c5716ca0bfc91081d906de39229acc35315da2b0c558863f07de3c0a91dc6b115a62c5491d8ab08bbf198c34285df0bc24d64254553f8cc616941fa855f284a152404f82332a6f00a40c340b1aa4e1b64321913b0512198c34285e126b2177c05880032a62546ca9b40b18c86177c33182890d0a544c05884a8a6b301e407e831706f902c62eb85a50c860fd42af935901613e767ce87e90b8e0b9436e553d8c860a2433386852a72548c1f480cb095154de32195368007032c001553b82ca4ed2a9cc07b018242d2a9bc66305121a142e894c90951544e25c95131e0d549ea938353148106be28a940505ce13d20d6c1ad00ba06baa96d52d0b422a22a9ad097089a3ea2a99c2e10db9000e33683c11e8e000c23083f104e60fa414491caaa5712e42a5952b1efd54c636a84b90a1e141409d93b4aa5f145453d55279482549c547552da2de29ea832d0650ffd54ae1fa8562aa531e643ff55278532549689e8a00aa4709b410990b4aa430d0c800551f87d212a2261c4c31041546632893c6a9b71ac4a8c50af844e42ba641c6d90a6a168469085151905322636c8c890a6a536aa38c6b128e144f61128341299a3ffc18e434986923dec30d913caa3b0894a0f551b87ea157c7c7541f87de507aa8cc4b50a2a348441055178b3e504c7a155158d623d0aa89c6d50782495c8e2850eaa231834192550f842607eaa86c1ef0b8d542e0c08faf24a9542640f8821109a21048ba55079e2a488c41d55058cba1c2aa81c28909914f9e24593e6a2df1ac48b755018d6228b453d829722df12d48b754ff9e261ddaa7ec5a50be94c860499320a9f70bec1be54f987b612c2a7bc1d9228653d683382bc81630a24333868526521284058843e99b719942458cdb254610da7f1c2891fc5462e1aa865f044e462a154c62d0ca2214415487f716862e24a79c27b0ce90aa631686b110a2213ca7790530fd216bc15486dca9e318cc3188b5aa9df167c3588851109e414c3f494eda8e22082a75c5a10cae48da91dc2970b3e18e491d54e98c861c1aa73cf3f0fe553964658562a9c70cf47a850af8cc20fbc7db4f519a423d42809c341202642baa70c0cb0345537ea3c884ea2eb45d437954dd8966528aa6dc5151dad53661d18394a7bb3d749ee8542a9af1bcc31e8a00a9ab436c92b54538b42514aa69c6570b9139c61a0863d1ce153461fa8f8ea99f1fa4358911709861b6aa66c34122cd1bde19f86f6a3ff0a5c88691fea99718b440654c9818209b2a56d3ef0bf951362aa9096988f1b6429a8563187e52b46234bb3976615543588bb3175a425ca268840a98f187c78254c5a75a503c34254c383023dfaa60c4b5294552fe36c85350ac62a3c53d94ada6c252b2a5ec6430e01404e7ff901283bf50c40ef54bb858a1aa2a5cd361151d52de2b18f1aa96b00f401d82dca96751ac3cc544d8d621f9c7a14ffb8eee3feca2654b187362fbaa57c0cb04d952b628a8eeea95706041af468f9e221a3aa54c65f0e19520677c877699b7122ca4094269617336c585549f8cbe527aa53c65127894a2e94584cd0db53e2632f8f88a94b2a3c8798a86a4971e6492554a3a31a1a4c410900b2497213c925518d8c1e4632063c0c7014552860d1819f01320342a4fc65d17451bde37b8f0e9fab199c7ea549d9d863af42688ddaa937022406c80aaa9330f8c29e537ba6f61322a4bc18503063eaaa2cd38f28b152563f48832a927492442044c18982061a96ec32d0c511a3e347881ea2bf01dc01f803900e24b748af54278c8a122ca13549189160fc421d43ad87c20eb2621c6f321e618ec6215211814a4842a23d3b507d6511a8b7d16f1065523e1f183ac901f203c20a548d8d92522e32385c0a913146c8bbc6b122ee5132a18c03f007a17020efc1df2861521e1f79454a86f12d4a1b5123896a448aa42c49d0c8a156c1fa843ca9071b6c26685aca903479c231547f8c461aa27aac2990d6e3d52a3ec18124f151162ad94449f670a747d9547ba7161aa2a3cc6b7096a445a347c60f0d1e0c727aac4b51ea951de29486d322f9468e29991a2a8eb0e6c20a54738cda1192a08c489282151c636d84c5251551be026804f0ba907de04181f6a8db1d640bb546b852a4922408c1ef102151a62aa8a38a8cf40cc0d552ad811603849565465820e048a0d8c10702a606c2a31c033006e137a3b3c79f0ecd51863298674a8bf0444098545d87f6151aa2dc46f0829516608e8186a8af0fec7e9544b87ea512a405c4d70fa2202aa2ac5a10cb22032a29c6591f6d514601683a327d120ce3588832a80b1ac4a02544f8ca6510283fc66d20fd51361cd928aa8971224a24c66d08bd511e03f85fea88b49e47ae8f44a88718b4339544188de19caa1fc6530c5a0e6c237928b287b481c339543b842209b2a1cc1350a1d184e3f38612a86f145426d52498d624922a1ac3e3074950661f89418a86708a40f981d2a86350b48e7542f804e00ac0c3542d87ca0e92a15c6310c5a312aa14c489284f0fc421e54258c8a3db2a11c4c70e4d50861f7841aa83f18fc406541da00e2022a0dc169234d) (ReplayFast.packedGroup 6 0x2c435883f50c920e8c0c0854b0d3212cc353869f28620ce47978621009a26f4a37890712a624c44dc950706ae33ca1d1c0b107460cec06382ef0bbe2b0c5fa8d230bae28b417f946b109e3f243bb8bae8747177c06382ef07ea02c455880b103064454949864907461a6ca18945117652ac60c08f310665060e151818306650e8e058911525261ac41d18b1a937326e40f78930874719242a683a3007e3f3a063c2ef0bbe02c411580c70ac6320419a83390d360a849fa861907fe502a063c0b10bbe2ac411582ef0b461b641fa86490c5219ac5f589e7030252ac34d82a305424fd49f48b7d0862031a5f5c5a307ea08ac32486290cd64a4c88a8fd721c6060c34d8b7d8c9250c4a56945100da00ba558c22b0b461904144866715623f5483f85d704e61a142f484572a7212a2177c0b1068a3dec30d91270bbe2fac17786d90a6a02c41a2829b0666060c0c08f7b0c361b34a1891152526449c3588ac316fa322476b944d0a2a311c64283a32a31177e2ef80b119062fc4647d4b90ac649fc1ab8ed897e3177c64180b10d620fd436b818117e2153493f854906ae3f242598d23145a44fc4274ac386ae2b0a641c0b11906158c36b81811efe52fa641c0b107ea1b5c0c08f31295532060c089e6988705b40e14ab18512387a36bcb15156240e456945df81620d142ef86d71d99177e05891270bbe02c41a291270d6249fc1ab8a8b24162a1a5bec83b1df23f2456146d781620d1414d83330302323a177c0b1224e0d14366829b0666060c90491ad0302051c88a92930b461ac436c8b7d2972158c2eb86d7158643dc1ab8fc90966320c7068e8105de21325bec6410bae2df25fad27f06ae3f24427884d0e2e310c5fa82ff052a3202621d16714012c6e5618fc9109a1c5ca6b8b1a97d702c41a286cd05360ccc0c192930b4625440fe9255222a1ac45be94b90ac62b0c1ab8e8103de2a225bec6cd28620a6c1d18ac31f92214442690070e2e2df4895880919212df64048b7c874715347e783a31767228401745df81622ecc5f8854d297249fc76a864507ea0d5c7e493f50bbe21444278cdb1886401c8af818117d60ce42a486631dea1a7ca374bf197e202c276ac3f5176602c42a6927f06ae3f242ef884f1886060419986a70a91310e1fa86b115a6150c259913e976702c4358834505360ccc0c08ed52972310c41d8ef91f922ecc5ce4c4398862c6a76ac0b1068a0a6c19981810db214d49f38ac316160d5ca978ed49c3f19141fa8e1e9d9b158c05884b91ef6189c2a14e1f8456199c82a826f1faa16a42d286a503f20ce403a949697e32fc493f4c8fa24e53442a68ac317e33f24426871729492fae93f880915112ddea988b65853a3ecc1df8f44936b3dac1364951897244ba482c46b28ad14761fa855f1fba423a058ca41016212dc19e8a00896f0bfc1a9829924964634a3540b192a228b4a9386c906961ba4847854d16ca02c45208353136a213c3f488510fee401c14c86b117d62df45bf890512022d6c2d086570dba445ca78916f06060c0425b85c50cea1b6c339851d01d611bc99c931496cb549c1a586e90a9a1b2484786472862168c5208353053202c436c8beb16fe1ddc427884d1e222d945f8853529b62dda5f8c6d509722fc43544b6596b62dfc14c83250ffe0884598907f0cd6129c5b2862908de150470f4bf1920e05d47d94beb94820d4c14c80b10db22fac29a8bf10eee213ca6d8a7a97e302c45454beb844a0d4c54586510eee53c479d882510a205d43dc87f714a63c1c5308fd907de11bc5bdc23d083126d63bb8fbf191d25465208353053202c4403ca8b150e1a4ea7787768163549c05886432276290414c83530d2625444038f5b067626d417f8ecd0d92190c89d86672a7a2fc42f484bf1fee08a4a0549b58db214d43588beb168612d428a82251ea1201e52086d92a4e02c4321913b16f648a44da469394820d4c14c9527016212e4a8d86931eb60cec40382ff17e23b366408799011e3c3c5984c81a06e0bcc54481ef14312fc6364864322760a24333953d0d0a548c2f484571fee152c114942f2815201e7ad833b0c8644ec5f8880716852f5e1128f3a8d27549c520951b06a61b64058869316f72f5c17f8299190232345bd8bad011e34860f78799206e0bca640c2ff0532167c640808f067a52ca640cb7d20122cc261fc225067a3cea5ebc6430512199ca9e868507d217ec168910106f91a4ea938a412a3612e41a982990162190c89d8bf117de2f3ca8a87f30fa63cfc3e0880903d62e2414486672a7a1a14136826f08ae08848fe854a8bbf1b6429a859f1a42145464040b18162198c2d295270c86177c1fd862904421a4c2eb86d90a6a29041a98299245230fc3cc94db17ad30fe52083530532549c8018325067605d47f886991e2d2f5e61f8c8117570e6c76649b58db214d45f58bcf17de14541cd8ec88d27157c2649427051e43c22efc0b12a4e190c89d8a4112a2175c36c85df0512527c1a982990d6226d434984b516ee2eac19e918a8d271b6429a82990d621a4c6408bad16f6145411394e28d270a6434949b597d62f5c25a922092a3549c346c3f50abe3f7484a40b18162198c36a946f14820d4ca93864322761b6434695312a360f041dc931d0bae177c146828f246e405418b89b512a2260c17f839b1d4d)) (q (ReplayFast.packedGroup 6 0xa3c14682890db227c451b8b1b06d20c5c0b881630b36124ca504b1b85fe1ac414c8a85141612d45c2833d0f32343441047878db21e1c0df8f3119122dea3c3c6d906fe0bec4f8810b16363bd42ad846b0926162c1a982990d622a145108a6b14b612d428a856b07de114c74d8d3704a21e1a307c60f109d2c6e70f81710b2d004612c80b116363f1c008828d09721b64689831719e63b52689c0110972348c679c28904f20d4c51b893f14420bfc295813b0cbe4f9428486d5153900467e383530d62004417d8f7a80234f44358837919e6004245fc6511e7500461a98a37154222fc45d8a5b14420bfc32887770c62344c0084cf386ba33cc5054b1b81622c6c7e3c1bd13e13d467e38a0a963702c412c837f06f63d441ae82fb0d62288432f8b1a9f8f0d4c5c2900b10aa1ddc5504f519ea22ada76ac1631da93dee9eb8aa09ea31b641bf82fb06a60a646798b850f3240dc17a81351daa3cc610f83169dab12e4040852b0a0e166c28484930daa209ca1783c499e70d4c5c294ff1645241603d8079062d0966058825919e62412063c07f018d33ce4f881bd19e60a341478ed5117a230479783eb01093b5636c89f1037a320476a8cf3061601ac0398a850a2a1ac45108a5b1e5e05ac79886830b313cc625a82990a9a202c54b86cd05b2175c7d98a9d02ea445ca944f2f8d06166a640c55b20f6387c2cb86990d4e3202482c0b11daa2dec185830913e206f44824ef5a646166a482c0b10db2387c2ad82fb06a60a644828cf29dab32241448cf386a62a843bb8cf3109d3b363228fe29c3f165c9d585989913042c4f8493f837a22f44608ecc920b1ac445e88c114b628840f6859b0a2240243708a9d106a175c8298f43152d1ffe358885120a63d0a12cc0b10ffe1ac44828259141524f632e8ba484b3322455089f1037a096432f865d127e24f45d284931c3d09660de8279044a0d4c386882510a205d43bd88bd1182288412c8ecd017204ec0ce4c8996f60bec5508b1b0cbe19745dd8ba507f6124c8754b1b86a645ec386490581621ffc4828b1b05122e1a58dc10b156d241605887ff120a0a245504905816212e4085890506fe0c2c1848b1b044a20940ba854b154222f4460861903da3f8a482c9051637195c32e8c88920b089425c882502ea3dfc2a58aa10b1e18647f147ffa7a20d4c14c86b10d261ddc428884f109a1fdc3f48f11120a2c6c36e82fb16f609e459b8b610ffe18c47ec81751e0e2da25bdc37f06ee06f41b04b1b86a61ddc42890070ca2089445e88c1152e288441285a30d9a54340ba8a9d1f662542482c3530eee21443fb865127a22dec13c8b1b16c218c47ec8ab70cee24145b44b1b86a61ddc42887f70ca24f4411286331636296c41281bd06ba3f640ba93eb14d52dee0858ab716370d4c3bb884d1e2221443fb87b905321a4c32893d1044a2a5c41286cd02ea2c6c7838b7b14d53b3614681ed1c3f490c2cd8527202934ee144810a9a470dfc1bc828906c133cea4a8a849017167c1cd880a8c1f0a643074cdb8aaa295a307d07b24f212cc0ba88210c1e2092648cb610c625102647c29906a644f49e886b10e1a213438b944d13f1322654e951314d52e161a9808f146d2dee52d8a0b0c6211bc1f78fd916f64eea58dc3530eee213c32882990a9a533c7bf8f8f02ea186430f8825163608945c24c858cbe4d72641c69920f52d9625c86d5100e2d942824c81861605ac16c4c479f8e1c3a5f5c5630a85077e32086cd03bd2ece3f486b10b3e53b25d6d3b920012e2641d860d1e7e400a5bbc3f119b52b4e5bb880693733d0c25a9412900f16944a840b1975a2e245d98a4113720a64058834f0c8e201a4dcca4105322ecc5c480b113720d74058834f1432201c5f5918a93732e2489d8a41176626e47ad833b096e2b4a4dcc29913712fae19d8f5a976702c45d9835d14323f245c486432276213c3f48beb14f628b45f8c2ff28092fae0588b891766213c1ae834f0d6212e43f490370c8644ec5208a19145a0a648c582ff06761b7c17a8ff10a2204d434a850897672e2432180b122760d3c5d9870d0c122fac5f84bf59fba1c025f8d50114812fae058834f0e1a19747df8a892a2629825d9cb890c8644ec358884f0fd24f245164b8997122eb6058835b13cd2e265478a41053202c41a7952496fb195c4124b1b8b4a25449c7829f030d2c56332937a95871ac49454ab1863a26f67ff86fa937302c41a78b170d262c52301d5090c06182487a4953909e34ec41049318c5e1ac437985df1086210482987e928e1241ea2686d7889a3f2215bc781056d173619f84b68747191401f80392922457a154c6b1286d08c631786f2818f01e414840b18db202c4063890712620d1c94982a90d92191c9f793e90b9a1b5c19a83330c42189c11882930d421a9c15183a3263a433ca56807f251a14f4285952c874750c4a2883a28daf320405845cd8d920d1c949864727de08ac7eb81811fee19ac9f885cd295a01ec9fe42a9816224c436b8a8b05522e24598903917590aa67e482a9150d1b5e05883471fae060436b4931868e4a4c3218ff11eb63ccc34d81e7046208ac19992b124fe0d5c75d8e5f1bca0ad45a193cb04724214749490781620d2406345df8b3e443487943a396fa51bc01742ef87760e52063c0b1018e323c06382ef0bbe) (q (ReplayFast.packedGroup 6 0xa6435687ef0c0627e431d85532262254c2b483fb13f5180e3f78c890d5a0d4c14c83f516de180c4a986070c024f6c41284b502ea3c144ff4b6f991215449ed4b698ad22cf25abc63b0c6a29524a9c60309661bcc41d854b1df23cfc4a94ad3905e20b438b8ef922e9254e38681752a2124f63329132922f054495944e58b3e18dc3c34011864a139418c8011122e0c945ba93db1911245e19284e5063200443f7832514f11fbe1a08c888f0f197c113880c8d271acc9e4430386060c047f445cd8d5e1b6a25bc5690b090c96272851d1eb6348c1a984b7064a29d45378a7117ea293a25bc4b71a46387c058851b0d620d4c48b89ec896f139428e8f5b1a460d4c19284b70b9a44ec315869327aa2db45ab8bf516dd1a4e1a9822514ea19443bb8f3b10a229c435793e28b9b139419284b71eb60d4c2e68b730eee213c3f48c7a8b9b0d4c14c82250b9a462c75d8f3b06ba19445d344b78f0e348c4a980b10a361ac419284e50a3a3d6c1a984b70d961a4c3f789178eee1ffe5b4884e8fdf1b645bc8b5f1706245c48a8ad315321ffc7df469392a60d4c36c8299044a1fbc3288693104a05d47838a7c8fdf089445988b115023c1c569817516fa2a6225bc6b106a60a6425b870d109e1fa436f82ff14661a4c51744b789ca0d4c32f865117aa3aec25b835d17151e1e69180b10a360c94272851d1eb61e1c36587050a9a1fbc49e49538162146c35886d90532138c2b384b50a6a254c806493d86a60a64533869314c51fbe1a985690fde214c38d858508ea11b452b4787816213947ad851b0d620d4c14c878717aa1ddc349884f0fd21b7c17f8a2e864b13947f886ab0d321a5c321913b06a60a6470f893d07f6199478b862902ea088419287990fd24f24514493d89ca3fc43558643227653a45ec893d187e40345ed884e987f15a452e493d927a173459f4bd99a462f646288b6d0cba30fa70fc4e51fe21aac34c86970c86348c1a982990162146c70f83fb0cca3c5c314817504420c945b487989c3f348c058851b09ca3fc43558643227653a428e83531c3e146c2a685690fde213c42987e90e361b7c2c282ff08da289270fc4e51fe21aac1a98e1f0dbe0bfc5134e1f905e3c44513808f13f5348e2728fde98f72dbc9e98b3e98cf012c09d81ec97ab281c19e8a328b9b0cf451444e589ca0cec6448bd50b9a2dd2272c5cd17aa139419d8c89044a3cec32b865d2776402c42a900d18aa159c2b786d918cd000e0018a8498cf31ec6338b091a270f04a984d0d851233ce1ae8794992312747664c8f86ba09ba272cbd50b9a0cec6448c6f09ca31fc3288f3b044a2dd25d4c46f18a913965ea85cd06760a648c58c8917520d4c92587e905122dd411293bb1e76402c32b865d10aa31ec62a900d0bae124c8388c770c321abc87594a30db613946334c898d5a0962640c64320e12f5619d85cd06962f5435786b317c22cfc1128f3b0ca2195c5f285d717c5000e1ae800297eb11ec8fc4bd58b9a2f5419d83530532492c5edc7e927912f561a58a28927b2f5449e8b3e97b315745ef4bada1921c043218bf697134bb47b24b858ad23c2a5bdc3c10a1d173619d86b106a60a642e680b10a36492c5b4c7e90db52c6e2b18f18927b089432e8f3a8f0f12dc1a98787109a3c449dd89f4917f15a423a85848f0f1ddc386865d17b5182611288be8b9b0cec35882590b9a1ac419d835305320d2c304878729ba42423c3c55d06a60a643c38f7f02ea0c7c80588550eee12dc51947878aba43241a986d90f0e24f4883817515ab15142a3869921451e1e2ae81bd0b2e166470f83e700f212ac370cc832129182618c855d1eba0d2c19d86430e021a5434c90910c123dfc7c7861f08021b840c38029002a007408a91650a1e149c29583c5202a1e1c34246e185320d4c19d855d069618247bf8175063e1e643f4879b20a64f4486481bd0b2e144435886e105fe28947a18a2e8c13157432187010d3243241a98609127a4934883493d93ca1e643588299096a20842cf89e88c13157432187010d32424434d90c90d620d4c36c8299037a2fd42a28e1f0c4e05d40be807f00e601ac18f93dd03d21e6480581d3206e21540f582f305fe28ac25a88210b3e182449e8bd8927f197449ec56b0e25173619d86b10b9a0d4c14c94c11509241e24985988b9b173418c834c8f0f17840f645cd93e21734358833b06a60a64a51918b24961fa43c3893d0f2a0bec16586df098e37923c3c35d0f0e2cdc4838bd6927b0a24147893d092648dc49f493da48624fa483c65f12791e1e1fd84931e0e06649ec460f86ba067a2e6d3d106762a841a986510eee3cec428884d044a1fdc788910702ea3c1c6488b6884b30a641a993b90dea2e245d6401181621ac414c83530022173412c8787145612d430189db0a9a15540de8599144a1224513865d0c1e3ea23c3c29906a644f456a829906a644f458d86b10db23204483878696370a641a9913d0d621b6458d8c810aaa27e258dd51922ba180a12cc29906a644f412c8ad5837a275a12cd3d105320d4c89e86b10b9a09644838ad513e9241e14489f9120e27ca56ac29906a644f43c3c37f05f60c2c18486b110de21c44fc81ed289a166c42085112221096614c8353227a323c3288a06802302c412c80111ea21e1c5bd81bd06ea2c6c56a4b7b8f0e) (ReplayFast.packedGroup 6 0x180c9d086991e321534879884320a6177c7d384e322ea262a611c3531489177e9d086030bbe301e8ca884315e3414c8ba45df931a4e8430186c70d561a646208c33096a0fec78c8af10a9615340c085df0532301a4c6d3a1189e180c36386990ad215ac4c68c87191641ec5998c40931b313c2b5856927421b1c8628a9f0d32150c2a686030d8e1aac599898b20f62c642868f831855262e36386ab188a262c4c68c2315e1431662785690d8e1a641fa90c527b23112611d519069e0d4c93e8c22a18b180c9d086c716662a7a061c6510d321a5480387f7103619cc1d7846b08be143c23080c32189313e9d08c4f0c063e9c31686c727de47dc54653ef9f4e19449f2c83b1df21c2a627cfa72742180c6278b3327ca1b1c54193d114b12cce316855507362ccc8ca4c2398464f4460353eb8d8e1a649ec53e58d321b1c6278fa9109a1c5c8ca93d9a0f629629d0c6c70d962a8a627c6510c061b1c36586990e16214442690530e2e4e8478c907b0a9a43cc8ba8c4ea7431b1c5344fa78d8e2a7a5bcc6c716f13e0e1a99518985b19443884c1f81fe12aa599cfa728b52bee3658ae18d322c6a562c55514b1286e2aa917520961bea45fc5131d392116083879582a63e0a166c35d059a3ed2301c6c70c061b3454a46038c061b3434d800318320d145598b028c074e8436686c70d361e5450d80b10aa2146c301862f23ee210441d88450fd23be438d9245117e2b149ec94ab183e2de4570460395f64e8450d80b10aa21b343558c2d22562ccc9d08a1b016230b48fb86010c054f6657d93e4985b286c63d80b095f74e8450d80b106ae15443558ad31f352b1657d92671619286e61686cd14361b5c56253c99df23f22933c6ab0d325352562d3a1232a1b345624c2da24e1b3461652538c5e47da885c3f50a95325621d8562983f000c60f4bb58cd2499a5cbc67f0c512d3e019803709c12ace1ad92528f2b4e843ca865f172e0d3c386884d0e2e46543668ab30c7a47dc0588ac58d322b12559cb97169e0d6c3668ab2972f1e541268b4f068a4a4c0fe910b172d0eee1dd850e972f1b345484b4f8d9a2a443ca93a10d9a1aac0018b4f016215441ab8bb4969f000c5a7879506ae4e8436686ab0d322e5c64a510b86ae442a64aced91f86156c31d8c02969f325405893a10aa20d3c3ca86cd0d56197c386884d0e2e44ac0018b4e992b0d3c9d086cd0d32000c5228fbf109a1c5c8ca907b180531661a28332963b430c8ca49358c8a3f523cad3d9016224d43ca834f0d9a2c72616c0031485303e2ad8f22963b2c748938a42976b3f0c31e8b4e963b4e843668b1d109a1c5ca668a02963b1ddc7df870d192a197462c83fb09263f4c58e4795926a4f249ec80b127421b3434c8795172f1554562d07b14a91e5649a93d90162449c3668ac527421b340de8b97185a34ec166c2cd0f292e5e32b86ab0c5e46149e68279059a0df2570c003181d1e561448794958b000c5704935a7b202c43668bb50d9a4e8434c907b173e1554355863b1f860d3c49a8933158a49f40018b96a7b34f649f2c6cd126a24cc34d8003172e0d1493d8ac4a7b34f2435593a10aa2146c9dc86570c07180c9eac70b187e213a301c56f27421b3436585690ace449c616860315c2303c60f8f1b019653929e4c003224e29129dcc62f24d530b60018c2ca4bb18bc2e3925d0de54eae1d781eb29a54e8636586cd152d4d761ad834524a52b0e428884f20a61fa4561517ba2f63f2a11bc23708354d6636190aaa6733f2c988c47b09594b8e22f92b387ba0f1a945c099030d49361f49310a4970fec785480388da159440152458ace3f2a41ec4750c5e161441e86f29e8f032c7e98f47091e0f1a921c22920fd48ee14a86bf103d48de06583fb1e8a0eec7a3425d841e073412e81f4a44312e4848521f811202ea90cc53f0d5147a60a2813f0da647a2905c6c30e01482674e8dd309a23a52901c16702550ade15b8840a1ef191487b51fd8b4653f28fcc49327b1474e06f93a0a37f0374971413980d604e21d1d075074544de35d9136a32b1adca26518d8c8a52428bac6bb1e8545be317942aa28718e48a151658092474a8afc643227507960e581e4a2bb3da4042804908c143ae18490eaa27f0d74a9c441587363f8c2358415245a3d0a89ed4a101e2068a899c6371f8d348614c8d2117b13ed61ae8fb4a25f089c90c510d893a10f422083f3265143de24e8684a1eb122c22f50eb84320b52867c54f1449428e5128555146d3a6e0408e9aa0d744ac4fa5055867e27d27ffc21506fd3fde1a58fde9fbb1ee420a4fd98d96487a7e7c64728613f1e1cd8ecc9ef701e42544f51aa2a480c7cd4f3189720fec78d92570b1643aa785c0cb1e8d3b561a591be901f0fbc4074ecd88da10524a8c6cd053a254274dc0790955387e63d91f697b7193c5ed4d238c9e19ca689c64722753226046919298f7430c7cd4c3f8fd23e6a5edd2451f352f6614c906a971704148ca4b838c623f625bec65308ea510a5bdc6d516f52de66899512874f0e2c1d343258cca118a001c603064a000c5bc8fc9144100462b1945c80070c94301835316f23efc386865d002240342b3856f00052de642787e90c0600441928f9b14f12dbe328867292a718c45b047ef8cba507a001ca9d14d6000c4f845898ad21622301c01106a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1e6228c3301861a6c4f18b1b0c061a647e486350b3e2144426871721e615342a2854303020fb43c38a3c988b030c365869b000630749ae8b089883000c60b4c33a24e2c6451e4ba9a2c63efc1d7884f0a0a1fa486d46018cca117a0d7c601035e1a6c58c935d14791b3683d80b08c03030c30086030c6a1b3470f80b08f6f0fd47a28f048c0318040d780c30d961a6c61946018f6e310430081af01861b2c34d935d188a2ea2620c0c30cba1b349ea80b08f6f06bc06186030d961a6c3668f8315f64d7466d46cd990618060d780c318f63104300865f0e16213438b919500061a6c9ae8a388c0331ec0618601035e1edc00182cd0c061b3434d935d171a0e6c9148ee0988318040d787b7059a030c365869b1882000c9ae8b9898830d5c0618003035e31ec365869b18824d746044c418cbe1c4c620885098f718040d787b7059a030c34d8b1b0cbe1edc0d781bd0186180c36586ab0d3630cc31a90d90e16213c42687e90e2e43cc2a68c7b1d9b14442cb4c7b8f6e06bc0de833b01861a6c3658c330d561b7c17d837906b6317e9ed8c8713ed2c6e001935d17211ede3db81af01861b2c34d8b1b18674d746194b1b8186180c3db81af0d961a6c34c935d1636317c426871721e6293c84c936098bf030c385865d0006302a3dbc0c30c0602c43db8c4d98f630aa3dbc0c301621b2c3db8c118a9e296a3dbc6990d9606bc58d869b26ba030c0588f830f6e2ea60018c148f6f197438588530e362e140018c088c03030c30186cb0d3218045d48c5f01623e0c6088c4d0c6e0e6c2a78b1b18c23b343db8b849823030c3008c5f01622ea40d786030d961a6c34c8c2b10764d7458d8ef90e1619740018c1098bf2ea430080c30d9630ec63f8c6d213220ec77c870b18be449c0018c1a97531b2c30081af0186180c35586991f9618b43288afb22f6214442682fb0fee1c5c339867504f23e0c58d8ba921b243cc19d935106fd3e0e28d80b099b7000c6184ba9975230f2300c1af037a030c30186ab0c0218d47c18f8d0a22336c2cc854d24d243ca66dc58b1de6336c53a4f8d8c06030c0d781bd0c0218d436686c70d56166c2cb854d21e644c4420834f0fd21b7417d93b106f918060d781bd0186180c3658601279e31fc7c1cfcb0ca22bec42885110fee30967c6859a8c031a6c0d7935d0186180c36586ab0006180256dc639107d2af62cf863707de20fc55b460198623f2c57d88510a2a414c6128f4327a230220d7c6cb13e2030c56d86030d5606bc31a8ff910a2213c42690530fd21c5ca4190f2835f06bc30180c30e1e1aac56d863522622144829884f0fd2520a0d7cb190c061a640d78841109e43cc385854d0cba197c78c8abc835f2b6c0618b190c0202c47c1884d0e2e46541ab81af1f4f4f444ef41af8fd21f5456e84b5035d3e0e3f48adb01862c64385865d0cbe3d3ca4a80c3157a499c56ecadd224e2b0255ecad9224e2af27a7ca45224e2b1a645c3fb23f12e061a089d695b7030c0018b8115b5321e1a08a3c9867000c60e4b8197021b2c5844b818c0630cc879883b1df21c2c32f8b8098672ab4893854d0186180c31a86010b3e1aac34c8c8707ea3c8c55f865f0e164d8c428900727c629bc449889514ea20243228c3314e6198c7fe4c878a9a0c64507865f04461c2c4288a4f1e321fbc52e4c5f8ca2197c5d34c4fa24e49fa57dcfcb22c21732300cb1901861b2c57d870b1f9218045668e1f15b62e068938abe959b2b948938acc95f7213438b8603163e18d457d4b1f8d9627c258cc00301852bee8fb89e281872c6434d86cb0d8e4e845c08603189e41f441d8b1f2956317c77c856f01861a6457d8a690ad2403257dc0cb15f5317e3638a48963f4e843018c4f20fa20ec77c86c7163d313e62786c714924e841a086c71411313e3638a7727422e04301863523ee20ec77c91271f9249fa615c63523ed304e9168fc69763156c21b4b81a7421b1c3558c1319062e045d891271856308e1a0825897631b1c6118c1319062ec2622c6cd27cd30ce322855b093a303c9fd83f5087a439c842862121ed2ec67e48bb09827304c30193a10d8e30cc4218ac521e530ce6208c32846f1ee41f782370fdd310682991750c0530ce3638a58859b06f41664ac5958a29da611c6c7151a213438b93a1182646549f54c138d8e29da58fcfc9143d2c6636389ee96230e6c407498b873618dc2a7898a959712d45654afd87f63c5c0ca91f915f7232c58d4acb8a26135a4c6c65d07de20344288712931711b440742f985f20ebca1c45df85323d3c80140c38d8e29dc9d086c70d561a644c685df07ea150c2a5854d1f4e030c57e81811f06304a061cfa70ca2180c9d086990bbe0fd42a1854d21e620ec77c854b20f61b1c061870d163206041a98c2a81873e9c32886032742313c34c85df07ea150c2a690f310861fdc803907b0c6a1b1c355856701862c445bc8b1f1f86171c8c286731036093c23583af28922b2a061cc4f0ace1b1c54186990bbe0fd42a581811f4e194430193a10a861534879884320f618d43558b790186308c9e345df931a313c36386cb0bbe15bc2b3898b191652dc62f498ba742177c36386cb0ade15444c68afb1866129c23d85631dd5177e4c693a10d8e1aac34d85df1f4e262c6198c41069e2bf492a8353182531062aa95189317) (ReplayFast.packedGroup 6 0x4f6e01d85a90b4e0264087802e95630a641128ab0a7b316942d493d5842607e29e7c7350ebe06a2647c61d0c4a323a9b5c6350d6a4dac87952bb8b4a16a494c529b8596369250dc6bb143532de65b8d04a08b32f495d8cd29a2f087c34e85a30b4a1a5c85c90451a2d34a68a194e7011d349600d8f649a330fac6754ced843e499a675c21d0bf5326e6768c9b081a33aa68bc61d0c2e1a1267dcc9f1a2e103468c4a1b8c6a286a673d29b1979335e1288cd6993b33ec673823b193933fe34e86970ddd32866948d25081a328265bccb709a233fa9d8ccef1a1608ec65253ab99de34541598cbca743168c2d2937580fa01ec2fc53678b4616a49e053638dde0fac81e535d8d3a168c2d286970bea084c377934187d617e2982d2fb24d30f9c257526787d217ea82fc0c3296a417a916c0e123f3054c0d4501987ce40628c4ce6b1d4208ec6c0516381622a32899ce3d1dd615ec77950f99c7a3bbc2c18eeaa1eb3a64733823b1af5436e1a190e0a1ab16042bf8ee6a18f3e0c36f4ee39b52113c77150c58d5a4ee2772ceed1dca111c6d750a98da614f284cc06b00de14da82dc6c321513ff61ee83e708bd3f1e7ae8f4527bd3e9e01e93049f330f7402984fd00560f0a7a7c3471fbd3cc6025804f0a1d3bfe77f89ec9e5b1a849f94f0b8ab612242204f0389721b4c5c64eff948e060477f9281116249f277fc35b148d387ea1491e708c10be60f78fc906ae21444279007206e0be4a694cdb88924662641c151232531660279340989b0a6c62c4c45868e423c34d83309843153c8994c1389720fec0d795128cb721347888225067a400a12bc65b04ad30161a0822506aa2ed632f868a9763195c112863f1dfd2ea61a98f5497330fc4a3943c787b60f1a5c9c0c30c461004a3d4b8da8fe152a5c1c33b067a4dd25bdc08f16f33c4c49f471d84f62e0a302c59f2995107638e8322882f107430284168bf716942d185fa8d174004386868b23112d4e78593ab27792c861a093ba963f0d4c3bb4b1b89663c5a58cc62f0de9095e1a88bd903de416c12b4b138432078a587c6591f312bfe14d935c95e3024c0174add83aa44da56dc19f0132068a56bc0c3007a00ec16d498b8b3e262a569c3f121e92b061d88659218d0cbe1978f2c957b14442c94abb8b3e2b6a3c3c3f50c8a1a1421d8095812a4212366c63722ea153c60946cb96363c62363c1c9046519a63228b768c07191424e85cd87ea2ec21e0c84123290b361a2835b06f108de0c59366835f19a41e08b7b032a11a2061c2370b9a1a6c9ae87870186180c2cf86cb0d322c640d7907b059a302460a8637287e1b1a166c6990c06030c3c3869b26ba1b3441d8ef910821fa4421907b28d21aac6228fc915e230141668b8c835f2c6434d85cd26ba1e1c0d780c30c061b2c0588569189a3052498c3db0b351b366159195016241ec51c46c787de30c41668b9906ae3c0c5a945cd8186000c34c8f190a9a1a6c9ae87870186180c36386cb0d561a5436690f31086401c4988abb15fa2b0455e85cd0a1e2914566c3af10352b0634c86031e32153436690f310821fa43c38f9b01852af655e86990c063c642a686cd21e620ec77c869b26ba1e1c06180b1059a3f245c94abd8c061a6478c854d0d9a43cc41d8ef90d364d743c381af018614542b38c7b016241ec1668fc917192aee366869b26ba1e1c0d780c30c061a6455d8c210a2a159c63d80b120f63012498d0f310763be442087e912612aee30186991e32153436690f30c6a1a6c9ae80c30d8e1aac2e68a45154f387c7e146cd8d961a6c9ae8a4a8b9b495c798953b16f508de06180030c062c7c31a81af0b9a1b343c380c30b3e1b2c34c83571576449c56e951315b215a4058907b15ae0e6c8ca85551086414c89b8237154d2aee58f81af0d9a1e1c06186030d32301c55d907b01624a0c2b38b79158117362e686cd0f0e030c30186ab15fe2af431a8acd161e02c42a891f715a6210c93390531e862b9a587cf31180e2b9a566cabd0b9a1e1c0d780c30cba15a438680b1109a1c5c8ca8fa6957b2bfc2e686030b3e1b2c5798637161e19741f7870d10a22af44068acd044a2ada587c4e317692bfe2e686cd0f0e06bc06186cb0d3241ec0588569161e2de457f4b0f835e1a641fa85430a9a173483d80c30f0e02c42b486cd0d562b4c93389e08b9b1e1c06186030d961aac34c8b0f16262c84575907b01623e0c2a88ad30b992c863658b0f16261e1c061919510763be4386865f19052c3e3c381af0186180c36586ab0d32159c2b580b120f62c3c5798ae71e3215345698832961f145463d89f08d9b1e1c0d780c30c061b2c34c8ba919b62c3c7df8851109e414c3f4951510663e6c3668aea961f2c3c5904cdb97521e1c0d780c30c061b2c34c8adc961f2c3c28a856718f602c483d8aee95bb000c1ab8cdb15ba14542b38c7b016241ec55d912715ad2ea606186cb1752336c0018f4e9f1b0cec83e4f4f86ae3d3c3c380c30c061a644ec91271c3e30ac8ca80b120f62b5a70fc8431082401c3f487c105ca42da66dc00306ae2b325d4c9eb01861aac34c86951751320e0018adc976b030c36586990d2a2bfc5898003159a09347e48bb510a250745904c7b8736465486a90f88eeb1dd42e64c45a1e620ec77c89318eee54cc4984c3386ae546258dc54d21e5)) (q (ReplayFast.packedGroup 6 0x2dde1c180650f6646a41d945d381e62dda1d3c21307be17442fc41f787b20e9a04ec0d1004e009404d809d0ba607dc1e24c3782f60a8c1af4b7787b6116c2554aeb806201049574ae181be4d0a560d15b01864c02383d02f03511b2e8b18a6e85f3000c55141af8e0e2b0451d86cb147e3c6c5758ae1158228ec1fd86cb147e1a644ee8f07035e29145bb8a470186288c34a848b28ae283c14a82f897e3213c3f48f9b14792dde5bb8a490186288c3558bf116ee2924328870714821b2c51f8ac114761aac78d854d15d6292c31793b90de615dc92d4bf185fe45ea5bbc0c3144628f43628a430d86292c3838a411856210c829914313ed1b2e3838a410d96144c51e46cb8e0e290435586cb148e4914427884d0fd21c5c5bb86db14912dde3838a410d861b145258a3d1856290a365c7071482159c3658a49186e177452246cb8e0e290436c8ac11476138c5f88a4319521b2c5258aeb0c8628f429a8eef16ee153c51c4ca98186288c3558cbb10811b2e5608a3b0d321b2a5f8c7071482159c3648a4b147a5254420884f21ba47da560c707148215a43558bf1195229146608a490d86292c51e8ac10bba291a660cbf10e0e29042b480c314461aaca82884f19771fa4656c2ff0dbd32a63838a410ad21aac61b8a490ffe541261bc70714821b0c3628a4b147a290c7fc844d18552fc63838a410ad219745f88a490d861b145258a3d14864f946154bf18e0e3e0c51e4ac18aa220f2383c70714921b0c52586c5148628f434c907b180e28e2383ca3d1582290c3648a4b0e0e28fc0618a230d564f4451c9469212e21043f486929583030c61b8a228e0f1b6406186990a2a2b0452186cf0e0e15ac8488a3a9583030c51186ab0d321b24525907b147251a484b88410fd22fc2383c6d901861aac2d58afb0d9e291c38386650cc628ec5608a44986f40e44fb47078d92290c4fb86390186288c0ec86430b3e28f4383868520e243dc252922b147628e491480b722ea19741f7839b0fe6358472282351f6d1c1e3648a4315d627dc31c80c3144607643218707067628f434b827928120a2488690791472088c831913695d71b0c3648a49147a290c575855d01612c3631b927295d73d442af8a38900b442c2b1411f900a047c9d680d71eca18749b7411f961a201406b8c3715d632b401c8d27072e185c8a8811f0b9a310a575cb0d100a455c69383970c2e17345754bc19a4e0e5c6734aeb986e1a9434b85a9100a168c57593c105b62c34654837306da32d406b862321063c145e08cb787d614da5e0c6a50c4a0cc469383970d3a1a5c3778ce717ce000c5e04ca9961a02040b7946a95d730dc58688050072035c34e861d0c461a942d2869719522bac08f9191196e070c7e6816f02720e4c22f4cb79a4e0e5c30b85cc986f2c3440280d7186e4cb40b386a50b4616a434b8aeb025e32a49e0837305ad30de5868805186e2bac656c375195332ec65480df1a0530de40280d726592bae01c85a90b4e44b2402cca501c6201457592a7078e30dc6808cc101c6341427580d919521a7435186a50d2e32b49ed8b8c995b038c6938397196e29b261bd47115d72bac6524805994a039469a9471194a038c06c8ca9299e2c340b783e7100a1a74351850f0a6d2c366518ce2900b32940718ca3100a2bac2c88c3695d7039469a48058d3a1a8c2848ca501c6328c5868805195a2baca388d04995b349c1cb86230c2e10fc2c78ce295d7038c6518aeb186f51c466c4aeb9a4e163c4a58c371a7d2016586856f194a03640728ca31a4e0e5c30e86230c2e10ec66f8cc5195a34c44028d3308be2baa61bc413099a30da402c6230d462012575c06101ae2bac8528cd0961b16942d3932695d713a469385a30212245c586839b15d532c60b381c2994752d46589471194532c66589084a97f017403094be9963036ca668cb0a99f116c13a54cda99a4e54a2154cd8122188c35192c70a9109d62d285a704e951c61f49470a97f52fc09b54cb87060ecaa5fc7510f5e0ecaa5ac0e71a1552ce8d081ad8e821d840d654ad8b0234d2a35c69d0d2e51aaa52c71f20524c5a968c4a12741421607480e725a242146814fab80963eaaa51c6bd29ed406e1eb84812036147a663c15b029a331a67ac047008a33d2968c0e925a1527e0018a3ea923042448b411f8b52169c0248091023d4ca622d8f84823f00bc35186a5031e062c08f4d27a652349aa41c003144551fe441800311712e2e0a58b8aa8f732d443d547389e2464aa38c5a30b4a51c29cfc3d1273d51c6341903c89bf12d426f506d8c6a1ad4836546b8dde18742d186170b4a17d467586849297252c661d46b09ce13a4661546b9a5613c4663514782c2451a578c04b022a2bc2a28c16f0385513607a81c2a653168c2d39328a887188c3518542a8830204096543f8312070a8cbd197014d50e69388178a86f1a74351804b009e142a896c049225950ae1b88cfe9f5704347d5541d8c2e5072a14c30d0255507e21693aca83b1a5c38054138aea4f0a9edc04927b50f1e2d285a7078d4ff628f8f830a452bc62d485a700722bc27ddc20f04c23eea9fdc08b01c6029a9fac5a30b522c4a9f8c10727e14fce07481aaa10b024484253f182a6048a9f7c21324cd4fae024804d04ed4f7e34e86970dde05ac93b53638d3a168c2d2869726c5) (q (ReplayFast.packedGroup 6 0x19da261c4c307ea005c44986b7056e08c441d8ef9163e227443f8867248a143444c44c3802e224c35b82b70462210c3fb862f0ca2221c339847b11390ade00b86f111260adc26189151162179c20386450ac6221c7318017112615542a88982922b130c15b8017112601cc038807500ee22c42f38c91110e229443790e1073615542ff44c3807a0adc186803b05aa0cec8938893002e1adc261825911d5130e44980170d6e308c26149039126005c35b8903184621ba481c86f12060adc48a897903b222942f388b092f3130c48ec07300e201d403b90e0922b240c00b863d11261adc01d80391aa2090c11d8b1910861fdc4b34903807600f46e34017917a32a44528017056e1b0c1a387030c960d647958ff11126221c1cd891d1206245248ed127068e0adc36187030c96221c039807100ea01dc8708893073600f401f8b1c802f005c43f48ff8fee2dba00bc2b7134e005c47f891d24da245247fc89311fe1aec2cf8ab1007600f4112898512be0cf40ec85df12f2132c6df49859562224c15b803d007e1b0c3818ff10c9625644c4833d03b20e6c72848ff856e0b8c65486c31fe2270a00bc9a706a60adc19d80172776402c42a88ff05c632a44e185dd1f7e26fa47fc33b27761e6c8298893056e23fc4e784070c8a45d44c848ff91260adc1af8dd7228645d44a1401791260adc00a8017123a2754361835f054a23fc3f991751309269e4d38893056e2b5c48e89d50d861c0c382864b11de0e6c481c55d11de19c4038803f00ee240c258847b1db92b5e5588b1f06a601cc038807500ee2134788808f21c12ac615b803b007a1dfa4d3c6510676269c1a58bd71239269e19d8651002a005c15289a717ae275648e8ca91215269e19d89a713aa18246eb891c93ab19445eb88ee934f0cec3288893056e0e6c4bc86c311fe1fcc4d38bd711c923fe44986bb0b3e0a641a982b71e7e1c9c9dd9107096a05d478188fe934f224c1cd8f0d10dd25e648e895f2776539c786496f807a00fc32485c092cf194433a49578c86482a4a7c6bf052a1c9c26582bc91930d4c1a08ab08bff44648258f0c86bf00ec01e906285c727242f389ce856f17fc45b86ad10de0b8c1af800312d6449c4a48f150686076417f8295056d0d7e43785ff00e601c403a807706be436c8938ea3116d0d7e45b800306be130e893887e86bf17fc45b82e30b3e41f442084c31192210c8298bb310de0d7c001894112b208ac3338359051209bc9ec9425180e250a464c8b705f60b8c2ff907d1086414c437859f06be18f43568039007e0a4c1708ad7294e40044ac865d128e46347a18942898722dc17185ff20fa21043f490b686bf3c541a182ff052a524a171c86f0bfe22dc3568073007e01d426188410fd2259c18b82e3133a255417f834305721b7a171c8b700060b8a15cc78105fe0a5492482b909a23442171c967098621043f485ff116e1ab436d82e30a2a1a4c4a442e3898621043f485ff116e1ab436e82ff098621043f485ff116e1ab436d851112ce210c3fb82e310de18f400b89571282253c33585d704560d644ac86510cea485c13c932b04e623247bb8507032a0d7a4b3c4c310821fa442187f70bfe21bc31e88b70d5a00f401f807500ee449c4d391cf0c8219242fe86dd0db60bec2888ad70d4e000c4b5897912c61454328867312de11bc92b8966934f000c4ba44c38bfe21bc31e88b70d5a00f401f89d485c717fc437863d116e1ab401d803d0b42269c428884f109a401c3f487171e2a1bcc37a833b0f821b7436d82fb05aa252417184c2934f17fc437863d116e1ab401e803f134e275678a86f30dea0d044ea8cd1224e473c3248e6c99a317fc45b86ad10de18f437a8c9d80e601c403a807721b527564aa912712e9269e42087e91086401c2ff88b71f7e1ab436e82e50f8117fe45e85ff134e26166eb88ee8bff17fc4ea8f1f12be269c4c88073007200f403a898512fa08ac18b8d0519a2199c1448c9d2849334603a8077207227242d18cd10c9219ac7b64985863239122ffcca9134e00e401f85ff130a192c1fa855f087d17fe8968dc30bfe14744a145ff995201d403b85fe9b87224c8968e4d03b20a9c45b807300ea0c5c6e14e4d9f46221a6e1c073007600f403b853d1f06370c72982b11c9944b645b83471d47000c43f4dd78c96157c01c803f07ea10fa4d3c8bd235222dc4d3839b00e600ec01e803f00ea44b400188eb224e0d1c18b88e505fe375c72582b51d4544b6654807500ee44b42ffd15f0bfd44b64d38003073632a4039807500ee0c5c896894106b20d1c858869b1fe217fa896c03d007e0bfc89651a9917a45ee65488a4a25b076472549a7934e000c4b59127129232a44ce903911f1442e11d886e9cc701cc038807500ee438401e803f114a0e6c73181d910dd304e6098f069e3f000c893897c970b2e1478f9504a1bb15a4a82509b8ad2421632e90d8a0f319042e0506386961dfa81ac59f20693f3e31786f89e170ec42794e45800625f26b0c975195225f2699c6350c7a242a682c95f05fe2752681c59f1f6e1dac8214d018d76426a668c64928621b142fe4b1d83b23992419cb1d106526f614b86bf0aaa18ec4de4cc5807200fc7854cc187363c324dec33f137a0c7a65dc62f1f8532a63648fce8f3b1e740474277809a0124313861f04ed) (ReplayFast.packedGroup 6 0x4c9c1cb846323ce4632472c01309920874245866507e2232c22f937b01e20f7c7b486970d461a742fd852f121a142246fc5e71ee923160b592cb118a1b4c29b48c582d6470a16dc0c305b522f681893fc81a7004c7ac409b88ae034c06784af0952026c3339382916f004c92648ab89e24c4a452c0312949227639d87af017a00341d9489987a600dc07481590e3d224e22d80ce910f100c1c083a48f7b17143de845090ff004c0df901490f31ab435c8fda90e749e48a8486f81c24c5a3c5c16b15811a26009949723f517fe319822304f60912270c0130d421a9c79882ef005d13661a98ade8997065c86044c382a204da25bc22d0192028a1d1c47b08de30321afc4e10d121362171c013043a021215cc0131ead0ab60ab84e927fa20dc40e42578026012c8244241a2ae503c1bd40778caa53ca03ac6b9046101ce38b91f680e3023c0ec8f3f106100fe7478d6b0486391a01ec22704ad00ee35e9138802f190c9ac40158c72340a009c86f002a004c01f8017007601dc8bd863903b201cc156403b92b209ec4724017807e21e40388013002e01d41488077007600f41208e471ba60acc15a8e8b1d1e0d8c1a388ab1d250906009807722f601c400b8075052200f4837403f896e3a8c03b835f116d00e61598d6c8027004c45e803f10de0054009803b0072457c0398241047635c46a88347057207641598d611ade0d541b18d748573005432f8bd712810906437803f00e6457c01c803d1ac6090443c82ad807a39541a38ca9002a197c452887f06aa463c4184073807200f4840403f807e0ab419d807724da457c039807505c60c5c15c42e3807600f415782b11b8d0ae601d803d1c9e0ad46ec42ad80ee457c48e4077802622f201fc01510de088c3388013057200fc03b82e31392175c4e5801312be197c6828357052a1e2a03bc013007e0ae44af801510de088c821876f0fce450a01fc2b910de01cc01d803d007e01dc65483a324da3fc468e8e551bb63af435582ad03b225241cd84d112863b0c7d1853c855b25544e2899d05660ab426884cb22e10e8e00a82b91952004c1a383a312aa3584203c29723150e8e00a865f10de088c15c8347007200f401f86391bae0e8c43c81d91a06358c2048e6487470054111865f1286258c8218355231e1daa15cd15f002a21bc111865f002612dc79d897c80cf0acc6e94015802e21ca009c015080e004c1d1806704f60ae2033c3a300ce005420380171846248a1d1c01710e6019c00a8407002619441ab93c511d6000c1d18918880f1aac35b86b512de267215cc015002618bc3288039007e3f241ab88512a321fdc2a694010ced019e00b84b710de0ae448f834300cd0ae600984b710de18bc32882b912920d5c2ff42b9802619c4437827b057201c400b80750522194401d803f0d6e101c6e68e8d09aa4612203c4b7193a21ba15cc4b70676019e00b82b91252252435c80668573005c039807100ea01dc35b8fe500cf004c36b8b18802b00541ab82b8802b004c3288017124a24a435b8555278e101c25b8887069e004c00b89251252465442187f700ce24bc203862f0ca201cc00a88c5037a224c0a184c2912714a46124887802e247c4928929232a21043f486931271101e0098017080e249449489230eff465441d868b9df22c7a203c013080e25ac73686b71865101e1aa82b9910e224c00986510d6e15549e341df86aa2272033c0130ca2019c3178851109a1fdc38b9253244a25fa033c56f00261bc400b92451f9224ac7e58569296e249a00cc55308f63baa009c8990572005c494886f00260ae44a486d71e29004e2038403002e004c25b801911de237a00cc4070806004c25b863b0cbe0064485897504460d043454019880e100c00984b70efe1ad4738887e8027019c00a80130032077a203c2b9080e23e244cc2b913411dfe00b84b70efe0cec44c8d3311be22ac44ec22717691dfe01d803d05aa0c3444e440785721dfc203468b86aa1a2a477c93312461ad461148b186821a2a3bfc0c3002e24a44bf896f133a1ad425b8e7112d5101e15c84068bff1ae4a904407802e252478a883b1df23f2449442b9857222c21d1c03b007a0cec3bf90228573005c1d184071272000c491801712721adc039803f00ea237c25b8317123e3c541a182ff10820ae488844b7807600f406183451e51101e00b86b70de2179c2ee8933126e18d4203861b0c8a249446f85550736308c7e185ff12460d3c873891e87473f244268717232a0e8c37884070c8a221a1d1c8ef1f92213438b919510a61c6c01c803f1206250c4ad83f50c8a180c8c6843b0746458c7c1894708d6153425b4903a32a1adc01d803d0186227431e8c232256459c8fb854d0676458c83a8f2912c523be7e489031f92213438b91951e2a23bc378840691df19144774903909a1c5c78a8919109a1c5c8ca884f0fd21adc01f82ff0dbe3e0c3018886913b030c01d803d1232000c44c8f2911d522661a288ea911b0a5481a48679f960ade2268230802f005c4818893007e0adc2aa855109aa227444393d1198a2264446856b1dc1130e0c0819e856f224c15b8651002e18bc35b823110861fdc2618915110e2614235846f111a515c4334985802e224c35b82b70462210c4c1c7f712f318bc5b74915807200f401f855b088239a46bf846b2216)))) (q (q (ReplayFast.packedGroup 6 0x3c4459088f689bf06f442f90ef00b2265c4c0896d0d6e15541a98cba897b1b1429486d30dde17b42f78315097a013c26f89ca897b1b4c29493a3097a48c412b44ed8c92156c7f793d1107212242ad8e1e89bf2b5c85e42bb932621842d0803700660aec2888529133626bc35b84b509ba23543e680590e4e0a644b942bb91aa266c35b8861037a01642cb859b12e6153424983531976270202bc8b5000a22a401b8d270066110c15d886109be15ac4d788d50a521b4c892805728ee24c402c8f8502764bd44b983531bb9137e26f8657213a2184389835311aa01644b944df875e0ec44d784558a52015a15dc8a9116a0aec1e0c3b10cae3ea442890070b890bae1ab89be8577225c294850b0a521b4c89286c50dde17b418a8313010a2b5c01b8d27006200cc2cd80f91aa20444859405b8c82124c83885e910fe4904558405986b6335202ac6b709321f3c1e04005915208bc15d863700aa274c35a8e4f0ff61f4400284991349001631b822f13a6393c3fd87d10f761fcc3e986b50ade00c401b89a50aaa106c728860b0009015e369925880ab0aec45482eb09be18dc72787fb0f761f443f987d30d6a15bc018803708aa106c728860b1122001602a805700b601645a785230fba00142e244558a9a15544cb85290da63e3c92c84550b25137e35a86371c9e1fec3e88891093300dc019855509bd0bae11782eb0d7626a2175c637006a00dc2da87fb0fa20bac24c89a885d726a431b8037006a16d43f987d30ffa1e142e3881b075e1f0432b87fb0fa23be401b80330b6624ec17588230e2626cc27384ed09b9171e01a803305f60c34474895c8b671fcc3e98808893300dc01985110a52137425a89b2857722a411788b50932263c2d98c91139a18b473687f30fa6206c1d785c70ffa1e1477c90530cae168417587130576257489289b30762512c4ca42bb875e00d401986bd052a1ca415d84ed05f626cc294882285d700d401982eb06a60b944bd912712ba1af415d45b392764f444d988db28fa06f44bd90ef0b660d5449f89948b6721448298035006e26a435d85b2893300dc01986350d6a393c3fd87d11146221444884990a221374259907a893318d4727855b0fe61f4c42b84990b3a06f4432485790ae238c9bc907a90af22a4404885691d30a5415d48e3862a0c4c56b849f0b3922be376837e914718d472787e7108222a44578f8d1146261c69d88cc914718d472787e7102e1fcc01a803716de259c9b5846b04f2153445148af9152324431a8e4f0fce205c3f98035006e4dac729854d115e0cec32786730cea11ac13c88a38fa63be47df87c1069e07ac1bd837704da164c0e08313009225da117c8b50d8615748648fd924161c14315833b068e08bc01a803311c6242447486bd052e53d4734422f806621f443b88a3052e08ba736c035006e16c220bc47b082d39a601a80370d7a16d2731c7cf0f02518c34882bc9ca718d483e904b1c9d394601880372841393e01a80370d6a16d2726c6b7123d39160718203207e4fea009c01327bd375e0098faa9b9b004c80c4d178026345a6e1c01324ed2e4e0098b9298b3004c62c4dbf80264fb26b7c0131f8d1ede00987b6865f004c1974d63802648da6b0c01322b924f6009893c98cf004c6334b6580262d92219c013086534ce0098f449a43004c9ee4d118026542a682c0132889340e009940299ab004c93e449f8026127a668c0131f65331600993e09953004c93d41ed802607b264ec01320413106009937c9867004c9c54c2580264e02608c013202d303600992f0976b004c93a4bb3802649ba58ec01319a92c3e0098fae95c3004c77b4adf8026427a56bc013217525de00989769583004c813481980262062558c01320292a9e0098fc493ab004c7d843f780260fda2fbc0130bed273e0098f709397004c7b4402f802600ba042c013010927261b3836b277e3c8416a829d0bce2c4a4dfc1ef137d27166b8823b1ca9252635a8f3c8d271a4c4a4882c938718d43578aa721e524c629486d328ee49640cb81911262209a4dfcb0f1f5a24fa3c3c5290b2518863108786855b0f5c15648c98c7a23224d3c0e128252686023939e933b0a6c82f49918d4e3cb24c4c63728e926160588c40845f18e4a51409f813e08ba4bfc04115c125f60b0943e92eb1544608496f8d5a49724b5c3511a41250e2b389429257052c4954963820e4b3a449c0f3112512de1e694ca87fb0ff425b42ef89760bba4afc0d9243d256e06190fc85af030c16b42dd81860b7216cc0c305b11b3e06186ce8d03062c34044158d761052405c6bb1015256631693e292ab191488649518186413237bc6b90ded25263599222928f1abc90242c1806e0b024a1c55121d12506318945a927316a44a8493780260fac10e902692674bac2bd9466925f062488f492b820a048a16fc0c305bd24a6206886e924f052c08284f1113a4af2156c5770559248e4918f5b1486288c0ec8e5f03d2085c492c21506ed248e75d8f5b2526079c72f93cb04723a4c9cd8f34923f1b5c84b47098d861c2248ec6d528dd246630a861908c5142e027804b09721b4c2854915809e012c485c4b92721240e83d927927a2434480783db07ba11049a9859491f312248508461274e4722477d253089a4912117c013045e4dfa475c48b07e219942d385a51a4e) (ReplayFast.packedGroup 6 0x1b8c2f8915f234a04a4361837d05120a3c47093f92942243455848e192c2457c4b28539234a0df4a078289271a16ac915948f22b6238472e8eaf1bc635cc7658ed10566103451248e18be2255c2ae88e1122a14bc55848e182521a4658585690ace2bda094d15f234a04a2308c2e91c1104a628885390fa625944ab854d24da0cec4b9846b0d06125c2c588e10c6e04a40d3837d12e2253435d9175073634043f9922f0d2218424a6c7d305321f4c4b2926d0676457c2ee894d0a5e25a45ef8be317ba089418e900b0ace21542d8494da2be25346e149718a721f4c4b289570a9a49b419d8d29122225a447e8dc292d325942ee852f16e22db45b58567155a16c41ae911b1659244635e82970c6e45d41cd87f3245e184679f8611063923864b085390fa625948af89708e8f352c1b38d4e825304a44b984970be617c48af926d22b625943a3836702de32746ea8dc31b6a01341748dc88e8f04a48af915b1b7904a64ab8973092e14e42d5915f2456190c93689610cca17c48ad87d312ca17742a6833b11c20d9c09489ab1a520a5c1fd862904420c743cd905322ea27f2094c5ab24561b644b48149025228a43a38793122125a62f990e0922316ac1cd92291c5a38941048306825314442d5812922ea0e6c68092290fe638b471286911e7e16ec18f48e18c6e125c34185f30cca17c41be816f1b860124a9188e11a524382470c8e11222239c14c880920120acc4b449738a72457c321926d12c21994a62915b0fa625942ee8fe30d0a09e41b285ab24560cec4b88de512e6396c75582b3141a00f451849738b5648ac72f8eb11aea0acc20289f5176228c24b8ca251a5227e24b0c55f12ad23a6015802d0549183e0ce860f01a11e76041807f0a6d14e62f385dd12ca1f4c501853922be31c43ce8be08a73280c3e9896512ae457c32185dd0d862a4451788a70b420a5c04786bf0f32402c4108855096612d42d8855d212a29f454386d30a7215a44f48a631e2e0fec33288e88fa7179c3e9926d068e290a3e9c97124da0d1c2ee8a4512ca255c8af87d30ef2157c5df47d3a4da0d1c2ee8a4512e2259436187d3212a2d243bcd1750ef21fca3e9d26d068e177452291430fe61f4c4048a0f12c20d744ee4971a4da25b61a38a3c92d31f4c418496586a60d3c1ab8961a4da0d1c2ee89dd141e220c33382890be22464a9c80d306f923ae321866705123f8c2f8938504e5239647288eb1629257625c8bb30a9524ee332929c8b13214c38d858892431ae419f825892371afca604919836a06e46e14913868e171a484c29d03c524060e081bf1b8523de25284a301a61a0c1be48e985de2c74699921911c707443144321844e0d5419048db87fe2e4a46bd373163d23560f183091ffd05ee151817b06651b7635890c683ab1abc3f387e90b5e1b740ea82fb05ad171e2e3837691a30d6479548cf8d420a84151853909c12336a1e936891770d1c28e48b58c9635c49d68ec09153153c99c48a3a03a13c42e448978432087c16d4891892e0a2c06289190d09222e318847b1a450ade15b92448f8307ac3e04885a2f22fe435f8c7490ff195c3288bb885930b240f0487785963d32436c3e5071f0e3c1d44865811605da431c105259d218621483a490bf00c40718724906f054429188370985216e072931690b315a45c2485794860d0454b47a9a63210343d44839821205e23fec5a30d8a1aa23e8c5690e211e161a2899c8ee73044a1d476f82d64c6a3b5c10909d204da306c0d928ce257a305c355229d181e1bb821505ad17fe1ed845b2709173e14380d30b8f1b0c377893706f116d61a58a328b67282451a808f149116c632b87128a7307dc131948f0a0913b6a36873689bf048417d82d88837190c3424417892e4a821c4c3e909610af62e78f60857706e40da808480ab00c401a8037006637146a684311b81001600284df067600d401982bb068a0af44dd895d12360e2414a8055138e39a435e94f480ab179c4e6895d052a246c01a8033082e24ec1ac841b00aa213a20dc863248a26cc68888da882f17fc9e4876a87130cec30386330836273215ec2bd0c7a21b215ec6f9108221dc44886b907110aee15d841680ab1e0402a82bc8577137c19d82bb1175106e0188035006e179c4e386390b62418412542bb90da00dc6938035057608843068225044625c4490853926d615a44b989650c9241fa15dc63d006200d415d441789be0cec0188035082e263c47689610c7a13b220bc031006a00dc20b88bb0c764dac37c88430f721dc420d86110496179c48444178b6600c401a89bb12f6273448d82250c62105c3b9824a8b6700c401a80370c761be442187b90ee2106c308824b1202105c48944ed844a0aee15d86f889bf0cec1a5834724c6224443e8031006a21dc35f83890ede2214436863f044a092a20bc031006e105a25ec0f9095512666a98d7d09d635e21c4c0350066398a15dc389049508be35d9368836f06dc0dd8084800b08bc00288ba80af06f491885b50b35015635f89a8800b22d4454800500ae0aec44584bd0bce168424c8055037a43bc26f449993623bfc4cf829911ae1adc25a8727037a1f348778499130d015646888cf00aa13b446644df897a137c2d9805510b201644b08b1f0532537a2d9c85b0b6516d624780d28b6701644b48b1f109a)) (q (ReplayFast.packedGroup 6 0x904186920d05aa1e2c37742a38076419c78642418d861c142ae8240850f280c19e8a2e84830d4c272834f0d861c0c30d86190b920e14120929306621a8435382a30b9e0f7c1f28395222a00ba120c4e50b920a1c361908f000a0e240e5834f0d86423c12085c71af6399c760824313ed171e272834f0b920a1c3618703070a171c069908f000a184436187030c32185438945c789ca0d3c2e482870d861c0c1c281cb211e09047ad800506f2171c368903d07123f343a394570c211d1e6bd8e671d823ad412182af167117261ab8a0e8b5b01f4041829089cb1b0c1a7908f0e0a00141bd84e52512163c1c444e586a60d3c1bd81cb0d86423c12087030c2a186400285ad0e8e06f40c584e50302172430890f48e8f1b0c382855d0d861c0c1a78005211e18541bd8377062a1d1c949861723d20c4c30c81c301de0e840fa84e50ef60d5c941477b9d0e0bc470a4747869e3f7c0e180ef074246022d6c353069e072c361908f0e06186c00283350b5a186c1a7833506f609040de85c9069e0dec0de861b066a0ddc30a861921ea184427281b90092034c389c3df08bd18461d1914518510e8e1d18c0108ea2ff22e4c34f16922d4418e8b4d0742032c23d8f39169516b61a989dc8a7301f44be854a89cb1194234928929f1131606583a083970d3c7ad81cb03d20c4c49241cb9eb60d3c186837706f208540f180290396476c16c44839c6e35749878d90882b15ec2bc8ee6870b186c30a93ea863b0d5c59342f586a60d5c5ca42f38c661df2140c35316920d1c1ab8aa9276e2ca200bc017109a0a04788808f13f10a0614a801710a2401c427828116b62d241a38f5b14061af481a82f30d421b4487187f085e71b0c1a387030c563d6c0028b5f0ca2213c81b88510fee414c20a82fb05ea0bcc50188ed16be23c48dc85ad0cea19cc1c2820301d611f418e84c502a2432a18ec31d1dad10564798913063b0d6c554428185020a9c18e8a45068e248c1ad8aee863b005c18e88510ef6414c153914314720d1c7ad881112460d645cf431d800a295a140c01710a2414c00285d90502450c62442818c66005c42882a70502300c1a3865112460d645cf827b24010a0600b8ef9007104a60e585c0807318e43be4017800a1ddc52b40058d861774936864322be25943e9853912c200e400b8005050234a45ae88f316b60c742d885690ace2d540948b58863b1774002896124da0cec4b287d30a7200e4361864322be005c1408d29052e213c42690351e2212cc787831d063e2ca4110817515520d7478b88ea85030cec59d8bd3179e4eec78989450b6215a42b38bc9179a04a620a8f36800b1f4c094800512ca49b48af85dd14620cec14044538ad22632140cfbf109a3c449dd4129800a005c3e9896524da0cec8af86430bba239c5a28b4302520bec1b1836f082a25ac59e8b2507de11b42b486672a4602e42294129800a457c01c85dd168a005c5a1853912ca1b0c37786d31682195c2b3871310a2414c8ba8b3e800b14e42cf87d312ca255c2a6926d0676190c14b86bd1a5204a4002917512221fcc2358f3f0e4e3f8c78784b5165d001629c81290736349c4ab926d12c20cec4b287d3007234a42d586d90bba153400286430ce21b0c369850b23f61bbc91481e506e20d8c1b784151c663b2472b891109063a440ad81d7050110562f8836f0896034a094d26d067625943e98539007234a435e8297002e17743618b6d16e204a42d8884d1e220c7c0ba8aad082a2c6c347441596c60fbc4b285dd16e2005c4b086c300722db409485b110a2195c29c86370b3e1f4c272880d165a08841ae88ea825323f42b4856716c62dac55686650be20fec369841701a61bba01cc53922be177409487d3007210542e484150fa60894094896112ca457c2ee8bc917a618443cd900b200e21547f98bcd0a522f3c2b485b08c2349b43e9896506763e5a2e4ca2714620fbc31c822528a61fcc8ba8a28882b190c8af89570a722584094859f0fa6153459d8b3d0c6e2cfc8ba84150fe642bc59240398c2214e44b287d3007225844ab854d24da0cec32185c88c231d1c3cd8611100217744b287d30a7225840948d290f221fc65ae880916511e46829863722ea2d8c5968b7107de089ca2a47478a7225943e98d29007204a44b089570a9a49b419d86431e1e15742e48b2916562cc43668b2c8c2314e44b287d31a5200e44b089570a9a49b419d86431e221fc478785c9165245d459645c99a523f8c1ae846b1552244455644839a52011c02288f5121e23c432c85c910021fc48ba88fa8073457c936864312ae258409483470d8623841b9816f25f21a1430e890d23d21b0c2ee926d0c86457c4ab834712ca1f4c29c8961025223840d383730b1a05bc8ab92f90d0a187448681c301ae03bc7f186e30b5648ac2f885f3234a19c40fd8039285e14fc1e2850f03b500e62d5948f22b61b6401c8827079100e601c84830e8e1e4475386111cf91e464a687910ff339fc1748e0a8e8f1fe43a38dcf04762cf24a6ce891ada08ec4a6479187a608240aa83070f224d0c4bf91bb008e3622241ce411c920ba46fa40399a5200e472b8e5b1abe396498f8d928073416424180391a9d120e4a682b30ff237842418d82929b3aa47558e1b1b3a111c206919e921b1b8c48c801f003a0a9490c928091c3) (q (ReplayFast.packedGroup 6 0x176454c477b8546072c094833b0f6a1fac3bd89ff052e1afc1a994c08ef71fac3da82a304c615340e5812906961b0c5a083530aba42545a1877b0a26159c3e947f18d761afc51747b585460d4c3da87eb854608bc0e547b58252098c0e5836316d615745b682818ace3b6a00bc1cb0696098c2ec82a3000a1b0c2ae90950502005a151c1cb068e28f40e582630a9a04a41a58347000a1fc41518bc3178e1ed43f5855d178a11ec28985670b090a8e35f82a304c604a40e58347000a28fc5218a47096a0a542ec8a45222e213c922855d14811fc60e583470fe10a8e0e5833b068e0d2c17d82a30fe31b0c84a8a3885470e6c15147b59df249142ae8bc48547288c4fb82950545098e0e5834b068e1b0c38090c90c561fc425982630f6a0d4c51189f714861afc0ec82950b3e1c9c418426383960d2c86486c30e02192c3f8826306c618ac09483470676222c3fd8a43145e29f414c891a8ff72eac3fd8a38911728a44fe8a3d00e229c23b6ca43145e1afc3b647fb944a01c44fc431d86a60c723f8c6c30e0218642a147b583960d1c1a98a3c8edb280c5488a7d044a16843b6401783960d2c00b8bca8f130d4c51c477b83960d2c3bd40f181e202123bec5bd24550eb619d85b5144618244fa4129875a1ed4094468b85321e24883428194de1a2c5b98be518e618fc1a9807082531fc414084030252072c1a583470ff62db45ef888b0efa31a2445c3531a511fee094800514ea1fc4140868ba44e1a2c40947f1825225b40e5477d8c8e1df21d6c12913c50a0609481cb068e0cec00283ad24c61fc41408bff0c1230ea3f8c7f10f6b14a40de87b48fe3498c0948ae88fcf03bc078837c8f774a040d2819f01de02121d6c12903960d2c9318bca845f0cec30441298252072c1a580051466072c1a5822f02520d1c19d8609144504a60e5833b02520eb4304822e8d7b072c1a5922a8253072c19d812924c600141d6822f0d7a0a5c1128a571526076401c91371e7e1fec19187bb02ea30847838a66875b04a4931822f0da6072c1a58347000a1b0c51c8a470fce0eb452147e783b244dc3f38817244d04a60e583470252290436981cb0d861fc2094c6d303961b0c09487f18a521bbc1b887b58aba165a094c1cb069628b411792630da6072c1a583470676001436184b90f6a191c09447b594a60a5c1128a872452076401c839b1e7e0c8c0ba8f072456129c2728e608efb12e436986c3025317b409487fc875b168c32385ed0759091e0268213010908be35e822f0da6072c1a386c313ee0a5c3be87a30a5227e4377836325360d4c123477d839628041a389f7000a281c35e8a03045e1b0c84a92290502153c1cd847b1a4e0cec3288edf1e763b7437f8221225e41fc25346bd8da6072c1a583470d86168c32385ed212a0eb2140c281002d0eb68fd812991d2502c1d28128845f1b4c0e5834b068e1b0c59c822f16861e8c2948b3b0dde0a641b1929b06a642b4123ca032452167c35d839b22ea377476494230fe508be1178a0303960d2c1a38b39000a2d1c19d8651048e2c941cac2271e75091e00281cb06962d1c2f6856f0d86176484a8b3b08f62a941ae824728ae2da47764247894e12c48e5866d2a7108be0e5834b000a1b0c1179095167508be2d5840324522d1c23d839b080615bc76e84a718262d1411792071115072e1ca81cb13ea3d6c0e58a030b3e1b0c382855d0efa0e5438186170a9a423c35e824713fa0e6c1d689ff096a2b2c91187cc875b1b4c8fd922928be379c75e82b1056a3acc0f28e64848f072c36187050aba28020e5c6c30e0a15740e587f1048e0eb43da8d2914811ed600281cb0fe2091c1d686c30e0a1574847801703b21b0c381862b00e2291c51e91370fe61fec77c87bb248a3efc6108a3f148a304c51d43ad8d860e548478a25048e1fc42cf86c30e0a15741ca81cb0e0618ac2a68f5b211e22d45148a23145a1aec1cd822508f60eb43da8ef908f61944922880f1f7e28ac5138c1314610eb675e83ad1d8122d61ca800514651db625a85de848f0014123840986323bfa123c24704f60c641ca81cb12460d6493f424786321b0c382855d072a072c8478247002e248c1ad8ace848f0c640028eff0d861c0c1ca87f1000a18ac0e588cf116a076418c859f0ca211ec491867706b2205c40a927f0fce1db41118f0d1dfa102412348b5916a28ca467c7f10d861c142ae83950e06186430b8f5b211e0014516859f0a9a1af40ec8a6f15160e6c89b82950fe61fec39387bb096a250453d8a610da647ec7e888ce8fe31fc47ad81cb072a0c64491835b13d122d623d8651102319dc3cb87768fe33d6c0028a930d861c142ae839503963d6c84787030ca21fc451780171eb6290c3158f5b067a08947808ec1116a10241d68ebc8fe31b0c382855d072a3d6c84787f117a211ec5f747f18d861c142ae81cb1eb6423c00b847b150d1f4e23d84ad18591e461128f928efb0e540e586c3211e1dee00b8b3a8e8f06640c5837a8e27125424780848c23473477645cf975e11bc5d145c788f611b453344e59516294c2378a60872b0c3436187030c2e3d6c38280050482139416c839522522c4c10c85f900525102272c29d16250e5612082010f1605ac01486d303c6235404183858b1a14da120c30d241a0b543c5912083971b0c38186170396) (ReplayFast.packedGroup 6 0x2e6c2e78b9c921b013c1ec808491fb042495a48f3809a23ca47dc0dd01c6351247ad1972619058e0b1930891e730cc01781c705b923c69e780bc91db02340bc48eb832e051a44cc741113123a6201931691cf1d2c29b84e31039181e184860691c3185c311843a91ab111c99f91e3096d233e07287150e461cd4397930d08da02a2163c0c3058e1aa2451ce7704063a2a440c1a9206602ea17cc2f9149521f613087a9841e07d2292c44f124d002e29284d10016003c3d44831879e1114493482f905e20c46bf840b1aed20c6206840f1dbd20be76e8d7b08263baa400cd9b088e3a5a2f6cee5089211146d345618412082c723403f807e0fde84089c486af29944048a1284c70a6c1318a4b06ae457c523435785360d5c52083f71492098c525921b1a2628e4521948914790d5e14d8357148e0fdc5248263149601cc34d87a31472344c5218ffb14790fde14d8263000a292a1abc29b04c6457c52542638536098c520888300e60d5c41d8ef90eee52a43868a47141e197451d8c4109263f4c4ee43578536098c5208883053a0d5c68289dc86af0a6c51c829b232a28f2131c29b0d4e0a740398263109a1c5c4fb863d23ee28f2181c4bf1489098ea54870f141e159c4ee8263147d01ce1a985c906a60a6c1fb8a41147a0d4c14d869b0606291c0398a4906ae28fc40085611496220c14e8d05106628e22b0c34b0ac228f46898a390a2a45dc52143f786a60a6c1ab8a3f00e629241818a4717e249121abc29b06a620040398a490606291c441829d053e1a9c1ab83eb07ee292c1a585ed1482098c5f88fca8bdb14ac56f810a87ef144444186ad0db620bc38b883104610d5e14d83530606291c0398a4910021944441834f053a0a7c353869b06ae292c31786ad0bda290413188670aa628e41fb900484c7220c2b482628bdb1a9c35081bd279a14242cd82bf02760ae467943579106344c5b285f484c728ec6b18f1680e70a6c1a98303148e0014525862f0ca20c344418801069e0a74350912107d6098c520835704f219d440a807314790d5e0028a4b11060ddc1be833b036a06e42f68247148652bc35a8a3b0ad24362181c29b06a6220c400834f06ae283c144830314920c343fdc91906f90c0e1a9829b053a20048af8a4b06ae283c4518a41060628fc3568883053e1a9c6688d211ac6153451d89f721ba113489543038ff61ab428b856710fa22043f685870b0a11ac074945714764374238884f060644421a8c351144117b62f685d90bde4f54a648084916f0f8425848b58bda17bc04248b1861a0de2451cd0d057e34ea445c53104c520c62a68d2090030d4c14d89dc8ff7154451e47eb91060d0446047d38a52166a2c4c58921b91f162cb85930f6b05b43bdc0fd116d1db611288b08d7b1944290468f818652ea2efc63d1809148611283411e7512fe88d8fc8871f01246e641e587c61b9437581e5071e1aa21d6c40b07a6039424087c70f8a1e948148f7325f90bce1e79306855704241eb94911f0620da117c4292759072e2de8f74828304540a04129820a4aa201cc4eb020a148200bc16f0a6d001600284bf007204a40e583470676005c15583ad05e600140e58347025200e425f801705560a5c25a822f1402280c9229035109d08be25f81cb068e04a401c8005002e08bc15542f383960d1c0948039097e001400b82ab06760bcc1d6c60913fd0bce2ec800503960d1c0948039097e005c15582970d7e0cec25a82f3222e182450242f38f32213c92293bb14010aae4fb8a3f148212d49228851109a414c8a18a430bb229142d0923a802f001425f80390252072c1a383ad13ee28fc00b8a450b420a5425a86bf0e4e0bcc8568a42802f072c1a383ad025228fc25f84b50d861e8c51c89f7000a1afc00b834b0b4a1b442ec86ef28be1af4521948f0b3e07648a1839b1b82392c15587f2875b1b0c3d184bf000a1afc0948297075a27fc4fc84b50bbe28142ec95171405177e25a85a10e4e1fcc2ae90c922ea280a1d6c55d2192089401c8633000a0a5c36187a3097e04a40e5833b0ca20eb453e8a510b3e076489b87f31e7e3edc19183ef02ea517452f43ad897e12d48648225000a1afc00b812903960d2c1a3833b0d860d4c2ef8b7b0b3e298c3b688a70da227a437781bd0b3217946064005800a072c1a3834b0759170e28992450ace12b22dac513248a159c98844bf8072072c4fe8347045e28f2131c53315be33ca01cc1cb068e001452381cb068e0d2c002910902520cec361803917ca2d1c5f68353044a4eec25a8799201621541318bfb0bb245045fb82a38b3e177a131c4b5222e16c435d8567175a15745f94039800a04a401c8a8080e3157456a4039800a072c19d8129068e0d2c8848039096a1afc1a9868f1002213449f8071153216842ef8221044a089c55a8b67166a0fec1ae8b5280e31afc25a83531ea61b0c2ec80711406167c39390950fe645d45af407186a601c4549403998ca2dcc11293bb06a61e6c8058f3f16f6401c42a8c5304c631e42ec803918e5098e1a98c650b86195c2d8856711462c1c63681ef21222e9c1fd84bf1e8d005e09481cb06760014151877b002e1ed42da4017854600140e5833b0252098c3bd8c6516e64eec1a9900b10aa157400b8c6d1532159c2d847b58d7e281c5408225096a177c2cf85a11526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48b2059d19d01652f468f3908303492f365e3922c9797207444e8750979314bc07781c303164942059c0b3012e3c125e3c75f0ec21d2c81492f7026d2f160a681a8978705340848bbf8e0e04da5c9c81d136e4c5a5aec10925512b968238460956f2b943048ab687470a4c1318073063d0066338801917264e846938397137e50747fa8f1b233a2c6200cc01907460fac9984b35a5f6420a1d1c01907462d7433894472192534459a4b9b81ea51425aec0190ce23c6c9824acb89723c8a00cc0190dce14bc1d191e880332b2c376837d000a2e4c29786d30746138c9b281c301ea03bc3c5801908062e6c6bf8e9f16ba36b25cdcdeb103a384a565c367000a2e4c36983a309721b9c8f991ef064e2efc5cd811d25162b2a5dfcf2300312ee606d81aa926703a44994bb39ac63c1a489c63512252ec60709312882f199420b476b82b61daa448c667112101de31980769207156c4814b4381ea2d0a592c11b16492eb60b3944c90c30f8443043f387e65362569c66515a50b2610b82c887f31a7c3c542ef87f20bba3dec16b1ef1196632c87bc914b03844524b6581862d9241ec9e113ce15a441e4bab86520df2565cb9f159520f64f089f113ce20f44ed4ba3947a29042a88a4a973f27c44f38b9d8aa2278a5cdc6a9023a2c925b5c0851866225a033ce4716d6019c7454b958a5e47a21d1c3a302e24ed437683a2959723ec5654b938ce23c6ca6884a696cf066c1be447388e63fa25a8c0050a790e8e1d18f7e9657282400189f6905f503495184bb0a1d173e872931d0a1d0e8e1d1818b087b06641be42f588ea0bd21d3cded16a23ae217ac44905ea368a1d1c33b09723c6c7c794c329a23d7430c83ed087a4674990807d25f61b4c905837d069e065c1ae850f078a17648b786510ce2129c1d38b290746173c780443d9e3653447c789bb0c3212e44178b2b0e0210f434a818902de4afc287482f9f1e18647ae94c309722454369920b17260d3221ecb850879120e4c28a8c887b23ec3389305087a110498184e3105e2d9c24184e513a52e160cb837c959738f45658e9e96cf2d9c7508dff1ad6374c7158129205e269a5b8ce931bfe0b9c7454b6b9bfe2e2c6e94b6981e649a25b3cd691bfa36646e8934b136e20725b1cb5d10392d7e40e874b0ebe47e25aec74d0ea240a439d949b04f6257a41cc08d10712c1e17382e51bf12bbe5eb8b90939b273458381a893a72bbc4e94b599b2246646ae4b558b024fca5a9d45d20ae151a5a8c2b31cd52d3e75b8e1305ce3b624b3ce151d720b9c76d443da1920f8c21e948e8b5f50f42d747978eee1e5c4b34b4d8b4e1694311861d25c5185630a861b04dd2d2e2178b88969318b43198a02968f05ec626812e83d324240f44b45a1e20cd25a1d2ab23b52d061f5928f0be92cbe1f38b2e967f0c341bf484b87d6212a361c6c30e052cf60578c33069917b62f68ee31dc92cee06f80eb1b352ce601383a8966b166400c4b3181c6039474c4b2f81e612aa179c44505e5248e002834c91f723ec49144839c72120c71f4b2b8ce2129c58c4acb9596384a594ce111d0a0ba475a45cf8746089c2e7446383ee484c2314b2781b603846a44b19963220bc527897514a52c96049832b030d2c6e2728d34963313947754b159c5e37cc1748e26961727bc00189dc887b110432590c9087a0fcc1d441cd839a07d2583c75f0ec21cd4814916b10de352257cccd7194d23ee07388fa95ef00fc4eb4aef829a05647024aed9d0639dc1738dfa95cf383c6fd82e51c092b5e18682d6924b38e47118e111b5224940a68ad58212023455281a8803327c44ef801913cd2b2e0a68d7f110236b255ac20b1fd1102e26a840b149d2ab674f8dd309aa3a52554c3e709612a967f5817894a300142b149d39af622046d449cd9b1a22046ab49c78d6a42224e2c5e501090b1616290d6887f04bc97a80231eca10fa4e0c64f0ca629924dfc6170c4610da21fc6170c4610fa484c2d912120b523f5c7eb10e1265661982d8928b25144ca846f15f126ee1f1838c935f020c4d749b3853a0b6a4d8c07d00f214ea4d7c07f0a7507e601681f8935705c418b433f93ba276c19f89f081e3087407849a9945a2a3c19f8a4092db2a8c524833f146920f635c883c928325044b644e58ce213942e3847514992696080801a933f4c240d1499d844a4ae24cdc1531fd1265e0b2930892a718bc3198952932718bc92d86b9163126061f58980929b25344c9496d92da36c40a78dba932b2514576494d81ce25324c9c94d01d6038c6ad47f993261fe47554993932638041728df693270b9c1788e72931f0b9c1788e74931b03a4021814d26864cd24c3c4f1021252fa4b9c04312e526062fe85f50432522a4a0c153128125ee08392da910302247be88810ec209ec8d54973808a01046c34971809a083c0424611a61a45ac6aa4415882a1842492c0e9124925b60aa8153029637c2078c04901e124a670c8d6b12523a524b5c04d010925a67f3830692cb366c8cc8d6a92c31cfc3a287350e624c34237934a92af366c99f8e96929b253407080e91acd25366ac80e51c51248e4918d8f01b235624a2c47b08ea2b9a0eec1dd05b525060ac814d1b65249e02480ed0109249606d8da89247038406d8d469237160474c4913a0fa1ad48b6490f845a41a413845cf8ce2) (ReplayFast.packedGroup 6 0xa0c1f593b510964ebc0b286d506510b8e0c386fd2129068e1738dd8830f068ca5b801903460344171845906de0d943f383f11e0e4e6404c82830cda097c22f864909f631640c3852f0d9d116617181a301a23c6c5cc80190ce2153425c8f07253a11849cd864d23ba13f427d882f08b20cac3fe847488b3006413c845885c7068c1f8801906ca0dcc1b780d10ce22b949fc8fd30fce0b8c23ac5ad018e14f2171c52d0a5e0b8a0d1c01901a2068ca078563163226ec7c741a381a2068c241852d0032123400c836f06e60d943f39251032a11d4a5044838032068c241848da14e54aa241c01901a20dbc1b9836503461f9c0249251032a528456f852f08eb060413084830ff211d417742f5a2660bd471c85751dd90bd62b985811c7d068e1f582f529a2153400c837306ca068c32882790a2211641a2883c88b30cec55b862f1f423f3a17ac01901a209e402584f909fe059427e8adf2a564094a68854d2a5605d4328804b067605fc0c0834d01861aa461983f3169217b433a88151e221c5c7e78ba50642305207fc52f0571034600c83e701a201fc29786710f4e304c2fe40d187ce14f400c83e701a203fc3698f8b009e0b8a068c01907ce03fc0b2804b05c50066338801923b21a5c30b85a5168221741f593a11a72021434e86a5000a034498188970d120d320d4d02d10350346338801923b21a5c30b85a5134a2d02057c6191e0901567af824f04a6365a00cc01900aa05bc9da80d10da61b9c3de86ed07d60cec271800506ce158c2018bc9097247ec08e9135035251340c3802523d22644995826d16e202bc576824f063a182455c41a98da6001425c9135023a24548fd856307ea0d9c33884e3031206e40bf850f048e22d404292a304da06a44b38b2915da0bd484184030676477494e8b71015e093c18e8609171d10d66ff842b85ce3a4a0d4c42b0352471a1dfd2510ac5034602a816f134a4ed2057cde51b46383c5b18d7480ab01540578b35003201541f58671276a511c03f81650bfa1b5406885630653173c24640d1815e01549da817106fa0ca433883eb00fe17f436a8165288e192406884b907ea304c28793050b9610ec2dc945881a3006402a83eb015e19c49da807f0bfa05c41be94470652059436a8f8b02fa05fc681893923a902be057805525f602dc3388019015e0154a2392fb086210d4a9586fd06963d9401293e8819f2a340588c38815f01541f593b502ca4bec06883bf08b202bc1d28f07004e033c4a28924815f0fac02a92cb077e4ed40b284e3080605240574459877e01549da867107d601fc2fe86d5288e006422c8563091b12e437e86ff0d1e170222cc64907ea10ea1dfc0550ce22732177ca69058b000c51d40b3a4a202ca068c055276a05c41be835d25f60b140ce8f051e0e100406842c580aa54ea049c08d1265015602a80930dda2e1424640bf879e3fa2049c48d017e4ea400c80bf091a0154373852f07d619c444081a30652024c21a84310da600141ae8f8b23f6245416285c105de02142fc83bf16790bbe03d85e50cde2e22049c48d00aa22040d18329003202fc9ca843101261b9c36982ef08c2013c27b86a91866248a21ec7670ad902fe00c848d00aa1b9c36983eb0ce2216c05f8563094e12e40be817f0a8247ec37f850f0b9e06a205fc055091a10f4201930309c602fc5ac443d8dda10f20d4c45911c6138205fc4030dda1234981805509c625041be819911f602fc0d44881891a1bb421e805490b70064246805514a2100c376930309c6216c7158dbd1aba37cc1be8b630332364242dc94d1282138c42d8dff1d3235ac7508bc70bdd216e4a6894109c60df40cc80bf1102274c2f7c57b0355123600c8473a4a22942162c219058904060708bc2817f1d7c3b0874b205202fc9a58bc71b1502fe6a8881d1aa502be4a680af091a06a43af87610e9640a405f8db7178e354205fc81d1bde216c6a9405580aa294400c40af929a384471c8bc31c45015637386d307d6006433880af00aa10ac05f85f908e6061c9c785cb020111ce00c855f2a5502fe00c86d30dce01542158671238e02fc0c3938f08b204068e2890a817f01543388f07238d0156373852f0da60fac02a80bf0dce14bc8f4805507d614bc080892708e5040636987bd020101563738b950da61b9c02a85ef0126061a2f7c05523ce11ce783899280ab006436986e70f7a1bb42a6821900aa084c2f281ff015e100c1f585ef08e6061c41780270142477423289c088e7250423945ef8da61b9c3de81010132061a080c4030dda138c7838100891b36f46ae8e17172637ca239c973129a2ca458a847312c902fe0c38093091902be36986e7017e17bc1f5852f1a4a02bc0c389a48d1f47ec34790d6934b0014a95499393ce278423a8924817f1b9c5ca89a50c921b9c00c84270b8211ac2ec80bf0da6264a4e0c3c51f15264e19d89c10972425434789f11326276a4d2c0bf134a100c37684e30201269636987bc891b061c04c89a4830f04740c3832b23f504064a0894d13ce278423a8e391bd235ec5e68e10817f17bc29783eb017e12344358084817f17bc78386e70a5e1b4c1f58d61023a01a408080bf030e0cac3444b599c5636f46ae8df316c63642440c8fb1d4236044408dae939b3c1c982496591f625944e68b5897bb04a45e9c74b0ebe)) (q (ReplayFast.packedGroup 6 0x5192425c0d9108b20e4938916a907b022447a482f8a8e0fd4a5c480b89ce0f4429147fb94f615ac53047f9820a245a3f3c0050d951f46819916a8f7b1bbc36292288f6f2a3c5008a410d7a2a2a3d3ca8f26da2802062c0c506c11e365478a2d068628023bcc2b10f291db628d851714d91bf607c86fc8ecf01cc16c46ff8562211237ecb4b27591b3e2758bca8d9b0d546b2468f949628dc19e8a0a8d13291c5508341140d19e69b78f648ceb343c2e4464d97aa291a324d49f150517f61a989f68bcb18bc3198a0a8b9f0fd41fd84a68b83193c46645b981b623c22d6c6b70d6a1ae45f0449784560d649af4491a2421a847904271892e124413844758c7a11d2138c0d30b0107ce0f982708b031a0c1bf41cd8422073227bc341165513861a08343144512861388360893734fc69e857f19c5123623d854f0b85114e2a7851b10b10e269ba8388874712d44054395874643e2188c39508a5019e18880668907128424d808488cb02047bd44539c7a3bbc2bc8ef2877f25d453c8553149d0e8e86a8e3b0afa38e21cac3951c7e15fc77842838be20a0a1cac5710aea38ea0eec30903b90ca630c861f0d0902d68f380b5275a025c232431d861e2a7a0eec29d03b90c3e0018a46813703cc04d42f58cce548a145c63d044a107207fcd8b04a237ea078c66508d1006e002801a81a3188c58e8f048037006c352869701a21b4c48a86892a550346078801b0dda17cc9ec861d0c46189430b85a90b4e14bc29680d105161a141c7827121160d841be40f18032006c2d385a90c4627b4068c187122a1eda00dc00501a2006c297852d01e203fc4698ab081ff03c40688019162d03c6068801b0a5e14b400c80f118da324c07f8c29065231b4649891515be2ebc5bf952b06aa05d480940d181a2006c297852d122a2ac2068c00501a203fc00c89ec81ff530c0c083be81a30014068801b0a5e14b407f828b95620a2444188dd1186177c4634285850a0a2c042425b853a0a7c119893c81ff034400d852f0a5a03c61b9836527f22ac2068c00500360344297852d003203c446c8ade81e3006400d80d106e60d9448a80f115c60d5456440f181fe096a068c01b0a5e14b400c80d118fe306c4d18adf174e177c5b940d180362454297852d00320dcc1b28adf01e21e9c06885510d6e096c18e88c91dfd096e76d8e350af63b4a068c0d104b503c61b2837301e1096e63085691db503c69fc852f0a5a03c407f8ae4830f12e45f540d58d722f7a033c30f0109006e00d80670a5e1b9c37680050ac61b4ca6191fb23d20c9c1be9365169d019e00d86e70dda061c2f3806701aa1914369833b07ea14348fd832706fa5144881839712262c0a06ac005135a1bb42468b0880cf006c37381870bce0d1491586ed0be6096c35b86450bba1324369878b0a5e0cec27184f71b86123425091e90d0a3f8c24181fb24fe5034436802723de0354193805500cd096e0c3801b0dda0014460848d13e1006e36981870f16001400d856312460c342f385dd04b60e5417a8b6d182e4d8463486b511910bd628882f514e62d5c4fe8a710cae1db4039895085eb3c6c17a43958bba00142b18c6f187a2dd460e8c77192e089431c835308a63c6c62a425b8036061c49185e7291e177400285630676096c1d19361072a3c6c35b84e10d6e18ec50d86fb1406315c6468843044a521a270c8c916b50e8e369830d054e1e2c00286d9230625d45568deb1d6e20ec1058155060e3cfc3c687410da61e2c6f582a71256519470983a309f247ba12dc005151e1774002856304b616b41a98f1b0bba00142708c970b02280c62d82250b711606366858089c3199c2ee800509c244fc57945ad977616b459b8ba1176e08944c58f1b174916b678d822706aa16b46258b61186a15a43058f8f10a20fb455d45ad992e16b45018c5b0b7318fc22945ad931616063bc8c5c872b300450d8c2684b730246178f1b0d9a305200dc1870a5e191412d801b1fc6128444a8dc28037061c12d86450bba14bc296833b00361a143268581072a2bbc5964581948a12fc5c84573947a28542ef89fc86a33c4c305401b8be6128433c8dc30036007c119942484b7061c491830d0bce0d4435b86450bba1324297833b09ee370c25086851fc6187c326825b069e01cc1be91ef10da440a12dc573140229045448a61143218f4112825a8ae7460c421883b200e3be43e8835689ef223c45388a10cba15a431a90d889c314bc48a8dc286a3061c00285e70c8a1774264852f067623045058a6b14962a5c54e8dc3044a18e42508fe314420d4412dc1ef04b64eea246c35b0ff5120e30f910306fa0c9c8fd44758c6a280a22cc0252a6d061e00c818713da0d6c4598d10830f006419d81871dfe29d41b7c6b704b1061e002852f0a5a006419d8b8706de2c8c00289d1192630c40dc8085030e17949dd8a990f36402c8038855103620242d883af177a15a49258c6086df001400c8923170e30c4186833b06fa2c8c0028c9306ba2ef49dd879b2016401c42a88090c162a642b48c1318c10ca62a88a8a85eb302c5ff8c190ad2271a171c22529d5023e32e808f2016421a141c5e72726370a0c3c3531861034661883551779006600c80d10ce20dbc9b1867123f903460c380d100320dcc002828305ea1b2a141c2e3003219c40c3800508ea) (q (ReplayFast.packedGroup 6 0x1fac1868dc304e23d34079827515ce19e47f489c704fd075e00282cb0c4a1a9419c41319a4e00dc68d8ccf15e2327c6748cfd19e20f5411d80451c89047e9638023061a42ca005c2572836002c0988dab023e189435283370c2e1a5c3818d27072e188c30b843b14a61e9c67d411f9b56349c1cb86230c2e04c421d8b0704ae4b1400585a3059621dc5168a53150e227c08f8ae71936075c38f413184ae002c6d586250d4a04c494d833715f1095e164800b0936095a164c6170cb20b2436146598cb2002c2d185a507d242e410f94711332158a2d4cca319b2038c64c42c98cb2507c2d482c928e22c0a32ccdab0016095e693839719ce29ba005ccff00160c5423585a30c2e16941f49471043e42e483884a5093a07b413a8257115a50dc44d888f1112330c1d883ef0cb1225645388950736222233cc6791a4d002e34b869d00161bba38fcd27006e1c7c0d9902919be33349998c9880172bcc0054b119a4e0e5c31186170876168c67d8ce914aa28940ec89f895e333740ad8d1a801715bc005861d0b46185c2d28b1115e24e6c342803921712c4636c856f1a4e411469e4ae7998e2b9a584c047008232aa583cd2707a60f54698400b9a4e34f41ea86d91a4e34f469a8cbd0016329219cc33906992c0e693839719ce4ec44fe403987be0f2c36c8d27072e34f46738d2f197a00e466546918d22350a57fc21926812be63d38d1e95e70c346d241318c2e1a5c09882cb0e05266626492d113312bbe34b869d0dde1a8ca1b8aef0a0917e630e86a50b46185c2d291d10bf2225c1a641858c4616a42d3818518492bbe1ef8d1693334ddc13a825712961a5c34e86ef01a62f044cc4aed8ab64c82573cce102a232fa19cc36306712b9630e86170d0a4e847b24ae3840e080c6724adb8c461a8c2a54abb803a2aea569c0f527392ade30e8617156d2b26037806d0bf52aee035812c9573187430b837d156f33b434249b3a35a26cc0fa4a998cf62e5a4e8cae705ce2742544c02902590cae061832a91471b1c4d982329097212c4514a7b9d8a3b0c2be8ec08cf30f341ea8d2a81f303e433c93ac943303ec65849d381ea310a345d2330dbd04ce1a9868a81033d34958915b026602044c849d185e239da4e6c9a91d31271e57c8cd8938b01547498e6f04aa366a4e0c5291cf126b600d8e7893533a5c6cd8e9511aa38624d2c61b20b9268e9288f051e0e267ea8f83288ba315dc74e41fd8ba207f24c9c74f098504c6099813100f24cb24c7c98f160e380a068c0d124862eca4c8c4b90a0e142436a88268c3f3c14068861e9317188c30f43bb805e2b841dd49858d2a1a642844973889245aa4b2c0f308b612ba38cd1ad1f0e1c62337c52f0a5a02122f1c5e31389172e2e5866e92a30f5c29144af87b612ba4a6c16123d518e60b885368497076431c824a928b1acc65649418cbe088c7dc462d8d5a219a2d7c62d0b5d232e1de93f6816b19948f388cb016924e613c946092670d6c3dd492583022c3c654491f8cd609ca114c59f162107ce11481f2922b34cc2fb490b8d5a1b6a47dc6b7119123c625a82970d7e45ca3fdc44d22951ede186834c8f1b210c8038ff2886f0d341bc428b8d6e1ad460c411da7fe19ca01ec18111e100463f3803d15fe004201eca4114022a3c01e85df143100f63db8011007a0d744c28437151903561aa811c802303545458a8f145a0a2c3fd878d0022280247ac6a10ddd0356547828b0ff61e3406a47fb85162a3c51689a914021edc008c7fb00224f9c2f386ca8ff718f435c87fb210a2982145c18102ea2a3c51686b9148226a414b828b140123c61ad834706661a6c7f848e18d72247a46cd2952311231e06f8f0922d509de20083ff04ee00ba06ac65101aa18bc800882f869e1eee0c088d88f333b0c70384e91d8d0bd606582f4886f44a421b46fd875e2b4a21bc2890cce0c341be85f10be6548c0da818f03161eea212c6b923fd035635b80d4812f02dc7b286fd084a108c3228097086d00f601e85348f1b0d6c626878c8dcb0d74a7046cd86b63132305c29910410d461aa83511e1d0cae35091ea8643182c78986cc84b71b941be41fb8d461a74470411da9523c4c190403d800a04741ae835b03f6096c13c87a71432290401e832a84b704741ad8005118e1e644178a8f14f62904537825b175120be002833b167e26a23ccc1fb07d604741ad835d000a231c0ba909903b6034c1bf833b151e29ec50c8a4114de0c8425a82990d6e1e6488b832b8bba2a2212dc54d105d07ee08e835b11f5047600288c727f223c437386e307d61bb410e837911ea0a2434185e70bba19fc33d8ab102ca067c56d913d03f62d3408e825b059a0cb4195922b03a624f212dc34d04b60e4c91e41a1933e068247ac8c711e923ee00287b691eb4fe40028cd50f6d23c646388f1061a0dec00293f919aa0d32478c8c706f9238e626831691c31a9458e8b8c91bb18741e3846891b34a046df48d3900a1512466ce0f1d620ba474148c787d6005a30fc6190c3e0fd4a0a484b840a082c7374839964e03646c8446d811a037c425883908da4b82461cd27072e238245ac6a526ce0b7242dc8b5082a216a45ac4151c7517a62f585e9010922061f090e4871b0f841c6485d811602346a447d99126009c3ec485b9c7e15dc71c412382ae048a42cc10726ae) (ReplayFast.packedGroup 6 0x2c92147a78016243a0f2c00b03c9090600582408847002c211478b801624d204dc00b01350fe600583f88ef7002c462477380161e2a38fc00b28111c4e005882a8e13002c8fd46c3801647a2354c00b12791a960058fd48d47002c9c74269801609a234ec00b25d9097e005825e8587002c161469780164cea33ec00b0cf9140600585008d23002c8f64679801647c232cc00b23dd18a600591bc8223002c0884625801618a2311c00b0d5112ae48284aa86170c2418581ec8c3b0c2418587128b4b169453b4617a23a47d2205c6f3081631f2307c00314b117261a985c887ff009c01683ff0bed17ee1fd94488bf30d144ad45f59f5227822e2c63d0c7627e2270c4e120aa27da2d4c279203d169e38885b10cbe2b1a2d2c0031479168e1a98a48893727c44f789eb08161ab47e1849b108114fe32785c48a733c147838991080201f4307451b963e2922250c4690eed126e7ce89ea88d32c7c7ce8a4488bf3f3ca40883a887f01fc8d3441f9f3e513a205c231078f1adc3568a76871b2abc2b58aaa8713002c29f9134870b08c403a86b714510ce688e86f885931aac377427f8ca2197453342758d3623d2138c9df13c627a44f889ed16662782137c9c11359095e2b3908c8477146c454421d920223da01cc083007107ee052883883e7036441e41d78cd607ca0c2c41f071904c601b8b768257010446740cf82b622f2051c35b168d00e6036877280271b244c0400b8c461a8c2a1800b159204ac05180130072002c30e86230d2e51c467583df08be033c6d581fb1431033e34e86a30a0a004434840a38026028c0b380ce8257004c01c800b0d3a1a8c29a92cb07ba057c28740cf8262004a051c5a3019e002c05140cf801616942d185f50d2e2ae4067834503f6002c30e85a50b4617d430b868527de189400986230d46152c9ed84a0819f002c2d285a30bea004c30e869d0c2e1a14933807f0d461a9434b812b1719004e06780130072002c34b8ceb03f63f320b4cff10be9004e01c80cf00161a5c009926703f64402067c03902d206140058d27072e1a7430e86230d46169468c947119d636ac46183df151a02c463580cf0a0a117c6508c63076231420c2c1690d3a1a8c352869727362e320b4c00b0026499c10c86a5112e33b4a0f93ab276227d208fca45140a0d0454e40a38b4a17d455b837e807300e4a38800b0072028c08f84a30bf601fc098c6230d46469c2a5411f8ab6162c30e86230d46057c953854b078e4f6c8d384691d35028e01c858f00161a9405184a3156e17ec44b837f0aba188c351834d030a152a01cc039023e002c68c411f8c3a00e430b91d1014500e62ae80388147002c8fe40398b36047c01c8131125e375c31186250146063c88f40398b3604c49df859b00721a8c34e85090016189435285a50b4e0cdc009936706ea0b5c68f896d293e4c9c4a541318b36153400585a30b4a00e400988b526ce0dd45e08cb517c62f845f489c317cd047e2cd8aed15b500e61b98013801618742d186170b4a1a142fa400b823e002c009801d23b61a942d180391e422124a3d4039802601ac00e800b06e20c34664887b025e09fa009c039001605a42c8816f211604c407e83e7010a047c30b81d70e12349c1cb869d0d4a168c2d282b906ee370c109821907120d740c982d7087e32d49b280131419075e005803902d205bc2c7908b026203f408f862305720ddc6e1818d032649a423988dc82d333fc098c00b02da1dec01cd4430072002c49b811f0072002c2c686ed02de187435286170b4a09d434282d727424d748ad81c3191e32d451884bf141900e634b869d0dde002c1ba81310d2e002c68b85f100fa047c30b87030d461894352836b18860c341988cc90072230c5888689163a3c5c58d403980160c3431186a315ca008c9488539007104c60058d1707be1874577811f0c4a1a942d181bd061a0dac95d833104de497c33a894b13b629f451f8d2913fd047e08f83eb2886006c005816f0709047ea15800a8027341c67b8251195d002e0eb823b02621a9408f800b00d60074097823b230e04c400581d728f5002e11d813128e2002c1f5936303ae0b240b49187002608740b58ab0843b349c1cb89bf196a09c469f94ad1966102c66f41698d4a047e9b382d6802708ec098821d28e24d8c30b800b1a4e0e5c31185a50b4e461c12b92870876004c33792b3023e4e6c0b4425784ae0b2611d813100160fac9b18533156109fe68f8cbd056a33ba13ac61d0b46185c2d2868515fd09c669385a317be52c45e742578d2e185c0eb87030ac508ee0eb88af0015075ea21800b03ae4c0c56d401b8a52006a0ebc1d728e24fd4098800b03ae162c11d801b0d4a0b6c002837d0b16187435190990ac62014662834c8477002c00d85a30b4a1e749a041d7801604c41f58adb03ae349c1cb86230c2e4e6c21d823b000a349c1cb86230c2e4e6c64a423ba6c6002c69385a30a66225455841d7801618742d186170b4a1a149a081d700361e720ebc00b0c3a185c3428d3915b60fac2ae81850bf105a66938ce31a6a33bc65e8cd31a2a082444c85ba82631bb4005c00b19fd047e5848fbb19e9002e12b816928523fd412b816900160fa495d8cf9008a4b1434b94711a162b8c08f81d70262168c2d290b90ce216a430b87030c4a1a9419b8d27006e)))) (q (q (ReplayFast.packedGroup 6 0x1734212859d01ea06fc14140c1884a179c24e86450a5214cc1fa85cd0ab621b414192850a92196407b8b25018110962f3855b12a9105e267851e8817403c2a24409811a04143af87610e6a1d2c3ab874125aa20740bb892b11e246ca020c08900820384018812b0365101e6cb82e91b15100604085968727012c7e0438da19a206a1c4c34729d10e1619e840686731b4c38443278972236c782430b81021652151cf4f0546001452489f7215a290c7fb903914450a8e00283190c92169425a855d1fee432459587f1044a3f7c19d800305462a52175c00516150b8e0018a9a84e3283c17189f3068209c2171ca0f05c6283c90e800504b22882138ca21000a0b8a0eec9d903ba09c450b42e38006287a0eed23510ea06f45078003143e01642cc85970a66285425a8d6f005204b417185551422122424e849f142628740ee856b0c5e28346a0842485c7283c91a921d119227ca138d235141e21d40de8003143e14a402c859684b7015474942298c7a1bd2113c6d3224214bc6e1421d89c21a3a0d4c0df088e22720b9c151020a20742679152818b1ab493540c1a6460dfa02cc0c100b202042ad80c10a6614c40b9821d018a15345748ad111c22afa062c081018214c429981730352031210ec30d08164c0c2fc41a98d6e1534328823110763be433a870c818b031420480c082e70d6456f8dbf06f6096c1be86eb0711030606280810a5215340b981a90a5214cc10e834f03421724298888b0182034a10ec45f0eee213438b82310d6e317a0d4c6f10d1208720b9c0c5010214cc298817315be14a42a683610cea089c22f81a9067622c2113c6f10d12291c5408f5514e906a632881a882e7031404085290a9a05ca0d4c70d089a0e120b9c6f102e606a41a7845f043b291c5408ba914e906a61bd87b706f905ce19d8b3f09c103162ee80810a6614c4294858b0a22153455883290bce1b9c37686e306fa0dfc1a7833b018a0d6c1ac8345064e19641c984b30c02156c0b982eb15e905ce23a85ad0df620ec77c88410f9e210c82984d70b4e0e344f4839b22862b3a062c0810a6614c4558858b0dda0dfc2a685290bce0df419d834f1b860ca40628271067229b451f88fb13fd03166458417018904ce14b82e28217124c2cd40c78c1e28e2040c55d0b36153404080c70ab605cc0d48a6b14b629e4235805914960d4c10e8a8508aa51dc1ed813b021612945da410b88d6296c5358a4b06a60874542845507b64494a3b865d1542307c4a9810b1442089c09988270bb208a454b4133826a05d40cb837b06fa0cec17d8132843b0fbc32e893f0ad621443dc87bf1312114454b83b10bb22a720b9c59b0a9a0204063855b02e606a602c82f882e712542358a5b14f2016402b8a4b04ea4de41a98f1702ea06a454e91290da2178c2ec8a372562188c3de8173152e0e6c4888c1311d637741588ea683530d4c8328a212496282c1d781a90f21031e4f88081843a166c0638493094612942a6843300b21284177865d086e1ab4185883d043a166c063849d0866124c25284a300b21284177865d0a9a10dc356830b010211ac32e85c5069a15cc27086f31d86376c800884309a23f743c4430b894a128c02c849d0a9a0c2c2008d0d0a8205fc24d85c5005a1bcc119883b0cfa3be4907837c886f016421b44a1976a177441444018a720ffc782815f027610045b5449b96ca124c2518d33078a141c0af81dd18cd10ce10e859b018e12742a684b90866126c35684ab0a96115c25044ab8a9a1274249843310ee12865858319092e171433a8a0f1f121bca24dc59b018e08744f784338926128c25280d30bba257422a83c50d062124a17421d8b36031c2a6821d08661274249805905de10dc356949f1f5215ac4268ef10e2e145484b8a4e886f29dc52486b711922caa219c59b018e124c10e89e513c627844f785150ad63bc2205c34508650876063859b0a9a17742f3849d0926128c25280d3043a102c2c042eb96022c141758abe88170d3c19d840b067229fc8368a7c881729745268a1b14c50ce649f8851109a401c38b8ff312922a42138ca5f14ba3d5451d40c78ab6185c2cd854d04e2031c43c911d081620ec77c884110861fdc21b849b04fe1c341a7911d08d6016418e83390cee1b5413c925906fa0f6c255449b961611ac18c8b6f1dfd10de88e840b10763be442084b924ae126c927843689370c743bb84a10b4510de25c925709362252063d11d081620ec77c88410186031c13f870d069e01cc40383390632495424d8efe867309fc386831d0b461ab425040c7a23a102c41d8ef910861fdc25c8f1708d61874063831d0ca216a2138c6170b361534892845507b651dc23584371d36307c138911d00b2042c19c8a5714ea393450e42718d861b141384437a24a10da085c34d021510de22a83db28ee12e424a83fb24ae3c5c069811511123d9c9468931086d225654f80031dfd16a633b85a90eed222608a9025217e3d9a15fc6d301861bbc15f8708818f18742fc91271092031c8d346178ab6166c2a6911d08d6222444c80590673225430b8c5f0671226688e846b13c6185c44ac8ff1085222654089ed14ea01645238689175121de07990a490932eac1bf483d869a3ed2005c00b15310cae005832a9073002c96e482b8016253204bc00b012d0b1e00582c68fd7) (ReplayFast.packedGroup 6 0x35ac02480ad001e38ac074846b029a15bc0d58761205205cc98c80a91d2a100c98e8e971d42166c45581b1a60638620b9c00f04ca022c70c9303010102b60078e2b01d209942a6814d0ade34246e9810502e635ac0d592db0ebe1d843b287350e9640a43a087b1255224ac25a829524761afc3938729102a1f340d88d9b0092020428884d707a61034056904f090e18cca3041b1a696257c9868089080a104441f80a682e7374c082800f1c5603a4132854d0ade34240b98e9d1d420b4c9e181b10ebe4c4c45592db0e6a13bc74b82950d7e0f7439387cd09ae26340ff82fd1d1605c449383ac85a7386400782650ab64ea20b9cdd3001e38ac07482650a220f5c8f380811b36013c1e0400f8ade003c74c81731c320424169858d1d423a74274815107ae245c26188370e9a1d443a590290eb21cec1c88dd324120e746b593250862024498e8956873b042474c80431662022c8eb92cd02ee2e2c19e83051d1e0dc4745439185a6163474e8ea109d205cc70c810909861d4439d856f001e3a640b38abb072235ac598839d01de0eb64b98d9a873b0f5c0a8804309d2130c3a591d703fe1d443d8839d081a3fb474a439d83fe4bfc4e58e968723059c56942d39d3e05cc70c8109001e3a6475082d31ad60e448f38e191b362cec42243919d3211242054283a63a3a520b9c17303cf4efc6e9417385063a7c0078e9902e6366c1c8814b020a079a0b9c00f0d0208dc2fd91e7046e11740b98e9507b2003c141843926390e460b98e95001e4efc6e982831d3e133c74e83e30722062c8f38681046e19b48da83f1087223e21c8d3bf1ba63a840078e991b362cec4188e9702e63a549df8dd305063a7c2678e9d07c6003c1c5839d09c60e44985439da77e374c7508d9b001e3a64224856f103a1d543cf856c85074efc6e981731d2a003c74c856f0b1a3a8474e84e907ae0a0c6cd8b3b0a4a207474b8751263a1ec420191d285073a849df8dd31d32479c34082371ad6110c598828308064c742fd428387ae13a4082848113261f1a0b9c397277e05cc904858d155905ce9df8dd30296003c74c81730ade10741ce91e71ad62cc41d68e9f0b1a3a841418e9c873b003c74c841d02e60f4c2b78d9b167612043e387c30f4a1cd41ce800d017910762218237050b366c135c4491d41079e0f393531ad5079e8a4934c82e7100c20681e6801f15bc2c8858f1d423a7474f815109d205cc74a84cd07aa23f470c8917001e4a7c201841303cf4c846b541739d42164474e84e90b1e3a7c0f381731ba5079e0f380fd02ce243413593290bb64a8a135cea10b223a7427481511b364efc6448e1883cf3a842c88e9d0b1e3a7c2b78e9707a2079c6e993bf0b1e06142a341e789d2079a132ce2b0b2e166401c8e19021238ac74f8ea104ca35ac4d3808b1549099693c8284833f067c0ce92c304ca09ac31442858ade38ac70c83e71d421074249844d11560a12226ce2b01b645446cd441d897a110c20e88ab108a3a5c22d8d9a883b04240a680db1b36174c74b84f128e60034a5f42d39662022c207872b015109160458c8283cf133c3fc41ad807238620b1c8e70ebd00e674f8039028315d47504067820a1e5201cc1bf048a06fc0f381410072058c2658dff084a276c74f892b0e821d845aa8e9900ce3a820b1c42513b605c474981ad25de374c20e81631bfe24ac17887411cde1d841088249035500e60df8039048906b60d3837a8073069c0df81e7028211342cc8ea100ce06b46ff8115099606548d18e9305a6241401c85c8835b079c0d6892a80cf054c0a083e7037e05c40f3841d02c637fc5c5892b09e21d0474b8761009e06ac06b824900ce26ba20ec0c309c61072226ca2d0022030c271941b1ba610765c58dff099613e427f8e9300e6188a0a0c1bf1d3e3a740a08dff1d4213a40b98245a836374a0a0ce9f1d3a15fc0f381bf034e132c0a08e9309c6091406180730a023a5c1e8831f0b2e279a18fce9f1d3a15fc0d381950b2e366c06d80ce848b165c51641e7837e3a7c0d382a71ede374c1228e9d0afe133c0f342d3935606fa124c0e901b63a641c78d9a848b06fc15391a483cf165c53741418282165c00841bfa0a2079c74581971bfe06fc153835d05d239bc8d68e4705664ac46e941e7834e21240d381bf06fe0a9c22c834d054e43240f389e920de275a0dfd051069e3a2c0ac81751d3e069c424837f048a06641ae8d9b1d4209c40df87610ec61d043c782d3032e37fc49582491ba50b4e6428a2284930cec1a582d30ac20c1c36c82f916561ab436b8228848b0cec0ac89db13ba0d2c14c831f13ae27c43cd863d044a10743b886ad049209147be820912d110de0af8dfe8867100c206917f1d2910960a681531bfe447c6e9440ba3ce366a1e0ce9710021b3a142c40b1d2d0a0e274901a8383087c4e541bf8aea2ee208ec655023a54320dbc66703da0a14342410b838206fc04240f78a5217742f880f702161154a3b8827050604540db42838a520a0c2f885f30bba1e1c2cb8c9d1bbd0a0e2498592836f43ec040410b81ee17c42f985dd0a5206dc085859b105207b207bc5290a15030624e85f30be2030407b85290fa60e4c0db40f7818210942f885f3093a177407b8283036e43b2141c8ad111e0f0444d40f78c8a199438f84c88183156c322849d0182)) (q (ReplayFast.packedGroup 6 0xe4474c8b31079e1c5418f87351c324cfc1ce4391843e0b0c715800f1bfe053c0988d6b00623a5c2138e95063e3864084839101b20e766cd819308550e461e6804703fe0024392875125be04dc74e84e30f390c7e10f8305801e0bec169c18d16e10b0e0988d6b0062100c74b8047043e07fc03f815901c20b0c74c84271d2a0f344528e19234e266c6e942c381c200c474b8047079e0b0ca0382c18af63a82098c4031d2e087c21684311d323a541698e2b02b203a4160813085a73a5c1c1821f001e37fc0a782c302622cec0c58ea1130e3862161ce97058311147504131808e0f4c01b81ff0e2a1eac160807f010600249a49407026222fa10fc21f1d150a165aa8e9e848f057c6e941f389d23a820d6c77b1ba505160078dff00fe020c07e8063848e01161748e6e801f00240258161001e374c0228e9901fa25f48458e19031e064475081071b3604cc0428063028a3a7c0a4c79d08e614f20a2c161001e011474c80fd001225f48458191031e366c7508dd31c32041c099806316a24d42031cea11ba638640838133011a3a4c74e81451d3e45a49aa8062828b3a7470c808d1ba6041c004941f1ad603640a29209084e12a44408f16828b055c092873f0e6a4ba41238e6e8267374c1e583e707c20f6c74e8e9524123a5c0ab8383089e139c1d987ad0e820492031c1791c31011602283711d160d9c749817302c2012c00480630386063c750813304260b947374133810a3fb44e583eb13523a5c2738e9c80c7003c6e9804506e23a2c0aa81731c3211ac019800900fa03bc07a81b9050a366c42e8d6b2332279c4f08403081a11ec23b8e9513da04ac22586650ac216fc23140458096003c022819102c2374c0d387f51d163a3c09f802b0046265415889da808b003c6e981731c323a3c0838e93063601140c78d9b16763a84046844909da45aa022ce931d1e05cc70c8161001204fc8aa811702320ccc022862309fe13642e88ea0808b3a4c18d81ae801f04348ed40098012011474e815b001e38aa004c045001237fc0078e2b02b2054c7458dd3021a0714022800f1c5600246ff81531ba604340a48142801f06f400780631efe01140a48009028a37fa031c045029200246ff8063026638aa031c1ad09c600246ff8115008a018c007815902a6109418f8e8b1ba6071627f84f9058506b60048dff001e451c049c0391c55011600780931c5606b40f981c50ade024c715800f008a09946cd81750485099606d87d11771011600780451d3a07147508175012638ac0048dff0ade07cc1218d9b011a2ee4227875f1d2e1d5c8ef810302f1090e0798b5283e7003c0ba8f7f001237fc00780451d3a05940258143005235ba0e2c00f0b32024e00780091bfe024c0e281891efd07160228e9d001237fc0e291c51c310716049800f02ef05d47bf4093808a3a7475085911d3200246ff91471c32024c6e9810702ee063c6cd8b3b011a112405ed4390179024e00492971bfd01160228dd3012600246ff81bd223d06ee1f48246808b01140078511001237fc02587c4808b003c74f804522d23864049800902e637fa049c00f1d990116288800f0b2e3a2c0dd8d6b0e8a1da40048dff02c203d40f9809307d2327412381ff043239bc72380450566071496c85ab1d2a10a49d941f39d1606ec6b580091bfe003c74f84cf0ade1d243ef87e10e7e1d5c030841709c6451c70c8107001e3a7c2b78557080645444768d9a8377003c74f84cf0ade1d243ef87410ec21f843a287690e6200246ff80930376018407080d9082e38ac6cd84e3031e1f6475084e71d2d06ee1f4800f1d3e00246ff856f035638ac0b080fd193a05cc12382191c3239bc7238557259a156415981c50826090c48940938a22164c007c1bb001e3a742c68e2b001237fc0af8dd302a6162c74c80e91d4215bc0d5875f0eca1eac3d880930a4e13f474b844526924d1c97f88871d2906ee2718093801e3a742c6858b1d3200246ff815f1ba6024c6cd902b0ade38ac074815303561d84814858b1d32163471580091bfe012c1ff88730ab650d449440939c563a840048dff02ca024c9848e188127054c049400f801237fc02585110102163c750800f09c6139c74b9297001237fc8a38e191d320f5c750856f1ba6055c0dd8d6b01ea479c6cd844904c906ee01980091bfe451c70c8ea11d32058459881770376063c0038d9b089245ac98787391d2a1c8c0ff890c82ef00248aa8dfe801f00246ff804b0a2202040b0800f02670624812400f801237fc02585110102163c169800f1c3235ac0048dff02c215bc74c8ea107ae374c0ab81071e96134c2889209098e04cc6cd80ef031e022c598803110d205dc3ad817882ef0f5c0048dff00961c8c0ff8fec8267041c045844919b607cc9868403080a104439c8737263a1e843a187591d2e51940bb813307690b4e70c80091bfe012c28880810b1e3a641eb8ea10ade479c0038d9b1676112404688c7017a1ce439e87430fb61f2c24286310ca2003c6e9803302ae1c8c4a8851f28ca1ac4182924684cb231c20180b682e704540c490fa801f10dc004c00f04ca002474c858b1d3a3a842748081015b0e4c44d4009801202b4007826515760202004c1731b3602b40078e2b260605ac7508e19089232e427184f11d2e08043b983dd001200ac9794173a3ce) (q (ReplayFast.packedGroup 6 0xf3444e876523f1029e75080090022003470c8093000e38ac01c93031ba615ec74c93951ad615a404481530b71029674780071c56036c3bc8e8a81273a840038e2b1d3a056c004857917721d8c3ed80a507ae024a052c0071c563a740ad857917721d8c3ed876120521d7c39a800d1c3200e42a680db0012342474c93951ad6022405480a70c1a4c3431f82230cc2203c1ea8093a7fa138c008400d800e38ac0068dff029a036c56a400d82be0032029c76123f100360038e2b1ba6036c8fc8dd3020e023455240079d42003c6ff80010012001c74e816f001a366c02480ef071e064c62c80851d323a4c74b83e309e23a549a787b30eaa0b9c40e8e8b1ba60bc48ed92d31cde00a434b811125321b5429a400d800e3a740078dff0012003427184f11d2e0f7400b400d817200340038e9d00a601fe1f383e307ba2732029c0010576003400780b9034a37fc70c8109009e3a5c22780530ea204c41b58e8a80a71cec3d7930d267e12dc6b58e99045e3a52006c1e70316366c0068e991676001c74e800f1bfe00044188e97009e0f7415d400d831a3a4c0038e9d02de003c6ff800101fa0f9c4b582f11cdd001e0078dff09d205440008009000e386408484c30e9a1d543ac87df036a018c74c80fd00a60dac0068e93034a0dc42b88e8f1d3e0c6c43292c91ad5014e7458009001e37fc0038e1900c63a6407e84e9036a042426187510f5e1444000805306ee064c6cd807f07c20f6c74a8e97089e12da03fc0ad0109018e27485770555014e0078dff06ce10aa020c1c72655001e1828e8b02da4efc003400d8a2200449fe839307960212003c18d1d26062c6cd800f1bfe13a428880010012374c08282ad1d3203f4099808512d60e4c737826d04aa24b2000c21f05f60004003800f16e1001e00094fb043d00060068dd3043e000474e815d000e38640c68197033238ac6ff8ea11b3613a42bc80db006f4104094400d800e10fc70c40018002001c18f8e18800301fc04180090a7a001c70c821f1c564c0c6e980011bfe041421a81991b36036c006801b0ef23a3a006ce2b000e386475080011bfe087c17d81bf2606374c0ac807f01060024008857b1d324e546b581631ef900060038e19000204540294007801a087c0048041000e38ac0078dff029e042401b801109c604dc3aa87df00c63a7415593fd1d320f540cf4063800e38ac0078dff0212087c0a78009006e004427181370e9a1d0402081750126000201bc0071c56003c6ff8109043e053c020800d02ea000401b84e3026e1d343a08ea100c63a74049c4fb01260d9c74789630ee6374a049d1e7034900de020800d006e3a7475080638ae215dc74f842d1d3100de004879c800f01040068093085a3a7c0a08041001a024c2148e95006e018c6cd80db000e087c0ac800103fe002400881b309c60f549898e9d09fa37fa049d1c1001a05d400492510021018e8f38041801a100c10f8d6b008238ac0ac872d10dd0106020821f001e0e42020c21f008238ac0078dff00fe01ec04180628083366c0038d6b001a100c0ba8001043e07fc03d8083001205648cc92ad114a110c2388e99095e178492883c8801b000410f81ff00f6020c0048093000e366c0528e2b02b2036c02084a9016e110c6b5930d1d4200c413287390e6e15d42bc87231d3e3a743bd800c808338ac0ac81ff00f63a640d680b71c5601046b540a58126366c0038175014a455c6b540a5843e02940a28e98814b03640528031043e003c6ff814f000207fc0d687150e6a09ac30841ad87a60a0a049c21f05f6024c715800f0585024e00080090bfe3a6410f81ff00fe01ec03682c122a2056400485ff1ad62cc40188e99255a227c20681b31d2a11e40fb85e9151500369c38dd31d2a041c997400180f6003400080b71ad500060498e190062087c74b80011c56003c6ff810902621d443d7814f001a01ec0418009035a018459884a908863a8427883b3096e0e041d28e94835b011c0ff807b0106002439283d1079a0f3c74e8e951d32523c2f584b08263003c6ff814f026e02fe2788ea080033a5c023821f03fe05640008d6b0062038409880bf1d3104c6041806d00f601fc0ff821f1d2e00340498e19000235ac023800909623a8410c85e91c8e04c41e883cd1d3a523c74a413181c200c40ac800903661c942bc87451d3a16ec0d640018002024c03d806d0012507c30f8e990022160c1ce40019d3e087c0ac80931c32003474b804703fe020c004945d1a5a3a6448d83cf01d20a140d9875f0eae0002049c093001a3a5c03d919d02620c7c71541319ad63a8407080311bfe087c0ff84f1026206646cd844f261a1ce43a789a102523a749818dd2826310d410f4093801e087c17d819720a238aa006ce97043e0bec098800d001e024c5c28e18833f10a474a4093801e38ac10f81591d3e100c17d81ff012605040078e2b255a06ac6b587650f62067c74a822f1d324bfc750419f808e00dc1e681b28127003c71580db16ce366a006c1311d3e100c74b821f1bfe053c1698e2b012638640848ea10aea13c4a3992ad115600346b580e9297e3a64221819e873b1e7474e42d3843e0bec1ce82d31c310e760988e9f02ea00249b2864b0e021a64791439185f60b0e0c98b7082633a5c023821f03fe04c46b58031058638ac0078dff029e) (ReplayFast.packedGroup 6 0x422c74c8bad1ad6003c6ff920308da386203cc0071c56002400080371d3a003c6ff80791d1e01fc4f38af701220a9c1588e8b1ec60bc494a8e6e812304844ed8b8b0922145c4f7407f8002001c715800913a63a2c03c8e8f0562048403f82d513b501fe00080071c5600244e98e8b001e37fc01b807905d239bc1bb82df235a0af41ac86ef161501e60038e2b001e01161b8836716e100e604492e512be3a5c12681fc806f001c715800100123f343bd8dd30002001c71580091f9a05bc29e80370036456201bc0071c56003c6ff816f000200247e6853d038603d46b580ef1b36422c74c80371d163a3c57b886305d2258473788df13d900de0048001000e38ac0b7800f1bfe070c7e689d31ec60dac1b880ef1d1e2bdc29e82f1061a00147378719067d001e0038e99000200240224007806e38640038e9d000200e48e28dfe807301fc0038e9d006e38649818dd307ce00e46b580e10002002409a91f90ec2058c814807902e24d2c0548e8b16e2366c04382e9019a099c737407f800e3a7401b8e192606374c01c8d6b01c20004212807f1b3602644498ea11d2e02b46ff810509e22efa03fc0391ad600dc70c80071d3a0004212808900fe37fc08a91df1d423a5c22785b880ff00e46b58403000e3a7401b8e192606374c0708001084a0024082807f09c62efa03fc08907ce14dc23284430b7100e601b8e19007200dc70c800100124e5474c80458582279a01bc175000e3a740008425001200dc0228171012237fc08480930a6a14f4a4c92c109c60f9c74a8e9700fe04dc74c838323221d4422187af2629024e02280070dda3a72048c0071d3a000404e80a4808b001c74e8001012237fc88f80a51ba6011400d91048123001c74e83eb01223a2c1738037000e3a740048d090ef6374c022833b23ce366c20491f8808b3a2c04886ff1d1d00de0038e9d000200246b5803702d6447c6ff80a7008a14da01bc0931ad602440ba80071d3a000421280ad1bfe00dc05b83e71d323e0449440b7800e3a7400480450c7100de7458dd31ad600042128091006202b46ff803701263a547c0931707324b9c02187430e460bf49f840ad800e3a740d3800100120594052809d014e14dc00d837e814f001c1f58e9c814b001c74e816500121b2c29e83e7238102760b286eb0d85024e6b5809302ea001c74e81a7000200241f1809d1bfe0594a4c853709f2006c1bf8af7100a3d6c0f2409d800e3a7400084250012029429a84e3013902960038e9d07c602440008425001201143ce86391d160ba47378f81262e100ca4783a50bb207e204ec08b232501160848001084a138c0228136812700dc0ba80071d3a00040048e9f13ce153c2a889df13e22b2c82d8534812305d400080e901c2036c74c8d6b1b36115c9648546808b1d2c3af8f7c806f00044f1400da3ca45aa003cea10af200244f380018012001c715800d1b36024c6ff80011d3a01146b580e101223a6401b8e1900723a842bc84e9013a17fc2138e9507aa033a04ec0011d3a024c6ff8ea109d2001c7158579008a35ac07080091d2e0f440674037801a366c0488e99000e38ac0228d6b01c200dc81480011d3a024c6ff814d0012042443784030bfe3a5c38392de8123000474e83d7000e38ac2c180451ad603840498dff00123a8427480ce806f024c6ff80071c561d3401b8091103a2d746e9941b1c3102460498dff000207cc74e40378e9a00dc0498b70806f000474e80931bfe00346cd80071c56066470c876b1d41000601b80071c5600048e04053811605e2022c00d0815000601b80931bfe00346cd8001071e05ac0b88e8b0856374c0068d9b000e38ac00481991c323a842ba8e9f008a17fc201842d1ad60384437902900a501160498dff1d2e13c45c582a70566391c94a8044806f024c6ff800d1b36000400480371d320e3c0b581711ba63a2c04882e71d260ba47378267013a207405f8e96813b03cc2ff896508b6191404e40919ba600346cd80f3000e38ac3a6874b0e821d7c05280e11ad6024411790831c3246849638aac814b024c6ff8007278638aa01bc0071c56024c6ff814d01d202946e98037012637fc0528dd3000e38ac074800d1b36029c0cc8e9305ce3a2c0b88ea1029a00242788e9703560f740b140a79d42024c6ff80071c5603a40048e1911564c4c74b84e307ba18e474582e91ed639ba052cea1036205ac0038e2b012637fc0a68009014a35ac5d892ad09c610343b78e94814b024c6ff800d1b36001c715800101da249c62c83e31d2e3a54278934f08ce2d72049c2471d42001c71580090242024c07480e11d3235ac11780a51d3a48242bc8a6e814b001c715800102ca0922049c093000e47e47154093800e38ac0a98121001a366c75081951c3200243b087630e821f6c8d080931d3a48242bc91691f063a7c4058e97263a100c21892ad1ad5024e0068d9b032a38640038e2b0e824684750819b000200240b2838f1d3215ec0588a8d0022006c1bd400d800e003470c80a7012637fc0cb837a81273a8405380071c56003470c80932606374c06d8009020a02940b880ad0dda14f2056c3cb07ba149474b40a7814e138c0038e2b001a386404993031ba6036c75080ad16be37fa056c093014e006c271800d1c32001c71593031ba6036c004816509fa526474b8e95089e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d64f4859f03b23c344a789e281db027c4f880c913da01a441d8ef910821fa44f7877701da27944f185150cea2c2c4a2912713b503b606489ed013e27c4034883b1df227bc3bb834f028e27ac32889d70c7a210481b88430fee1b5407682711616078411589db242e0a5417f81eb05ee04d48be4147819227b404f89f100d220ec77c88411f7e051c4f786ad1f39051e04f89f1019227b432889d703da051c0f98529013e27c4034883b1df23fe44f3856913c23c6c2b184b900361b4c7df834f13ae210c82981e12526060c88a89db035a00bc8a184fd07e627a20f9c1470da6027c4f8806910763be47df834f1086401c42081f313ba07844ed86b9229a12cc5668504828f027c4f880c913da19444eb814703db14844ee414783da027c4f8806910763be47df834f1ff204c44f288410ace279c4f19479052619d40a381e505c20bb485883711c0907b604f89f113ca01a4420883b1df23fe42b389e70bea278ca3c83fb03da4c0c0f989dd26e20a544ed41f3813e27c406489ed0ca214844eb41ed8a8e03e62c680588193032413880ed813e27c436b8068819303240f689eb13ae027c4f8806910763be442190530bba175c4f4870f22860d3c4ed9113161503260f689eb013e27c4034884320a603244f085690ad6279c4f293d113be175c4f4917513c5032607c81ed13d6275c04f89f100d220ec79f884320a60fec49d85fb01920ef44f18b2113ba1e2c35280ed13be1904150943315ba27a207cc09f13e207cc33380f913ae01a441d8f3f1df22c8438789dd069e08ac893828911b23f820f9c1ed13d6027c4f8806910763be40f989e10cba15a42b589e713ca03dc386834f1616125c43b813083e7304c24989e50ace279a0f6c667013e27c4034883b1df2210c80381ed13ce3fe42b489e107f60e340f6809f13e201a441d8ef913ce3fe42b389e50ad2278478d848b0ac507b614485a1013e27c44eb863d00d220ec77c8843200e1ee464889df1f7e00041a781ed08d6124c4f085f50fde0fbc4f28221046a106425c90110a9a115c2a141ed85123f8c3e0861483cf0cf41a8409f85d6275c04f89db000a424c4f7903913d1027e4eb915f000a27b43198b0b224e09c433a827b0f2d01a603489e7013e07b44f6409f80d2279c5ce90f313d2027c2f389ee813f01a44f38b9d0d5a079a034c9e3013e27b40f989e90c8201a44f0919513be1274648927912061c842f641f3813e27b44f185ab21e646542a689df1eba1274301940d0b25027e31789e30d6e465411886f513be41ec353809f13d60cec5c089dd21c612fc138409f8a9a278ca6889e524f241ec34f86a709663d7419d81f313d22e044ee809f06620d3c3bb85d9109e52544f741f393c60cec0f98b8113b907ce04f8331069e1ddc4278ac3111a27bc4ed830d009a44a20f6d25313c5079e89589d680db430c36e4009801201b20f2c0090801042e004810a83c300243c241df80120c2a0dbc009036d07560048326838b002411340818012020202cc00900b106fe00487b481a3002406841b1801219ba0d6c0090775069e0048914833f0024492419d80120aea0ccc009090505c60048b6a82c700244ca415d8012222a0a7c00912010536004891880b7002402d40578012015a04fc009013d05160048936828300246e141338012236a098c0091b7d04be0048d6e82570024197412980122eca090c0091a2104460048cd081ff00240f640ed80123092069c0091821033e00482b8819b002458740bf80123fb205cc00915c102de0048ade815b00244bb40a780122b02052c009103102760048ab081270024553409180122752044c0090bed00be004802e810b0024042407f8012034a03cc64f0a7e4984339406b83aa205a027d25b075501363b982d8809712b438540499cf60ba4752400980122304024800528fd0126435818100910026435800900960604441404b809e22cc328806a80130024024c35b25010026441804f11660134024804b033a4a040de836d06ba22840008271001209f407f8c8504a23a1c2b48844809f21ac4998883009e22844358079115a195c035c52110e1013e43581bd009221ac025819d02ea4fe40279073111e0d6c1ae888328fe09c407b806b0ad6226a03cc04f009a177433185d528fe22e448e86a10d5a226c721882d29563be401ccfc904e1009e31e81df04e100860108027005600b4119803880df256c451406d818630cc311406b85320c82034c3fb19161994389907080cf10c45a140558d3a0ff2022c01b057d00e632186a8806f0d1414d8ad6803f00444f3401d82c2064488f813f053e0b62007c10d038a050a004c00900d601bc03680691a490026035801d003e01b401b812f1b0a21ec0078da1056a0022007c00f1b3e01346cb804b1b160d8c1788da2806f352401b81fb1b22003c6cf804b1b160a9c01c82cb00ce361201cc00f1b3e012c6c58d49009a365c6d082f11b460da4000823d10e100de0078d9f009a0dd41b5800104da015443a400f80960134203400983c23652003c011175900060038e2b001e00040228e8e80030cec0048001000e38ac03c8dd3175a35ac65880ef1b36022401b8e9d02ce422c74c83d70062003c6ff815113ce2bdc095807f059e212c0e380390e6e40a4219934a80ff001c7158009000232c40778d9b02ce) (ReplayFast.packedGroup 6 0x3b120e5cea50412072c72a40818102027a119ce55058e3d32118c427291e3d6c2b1422f81b6089e8f38da084470b9c75d41cb9d4a08140e58e7a814b084473d8083014a000403d910106d601fc75d824f04e209b40c591e71fae00fc59542219bb641dc5c54215842e083402441638886111c11b8da0828b0a7c16b410f8b6e2c4a086c10d02c60dd4752410d828a3b0c07d821502ce04340878fa7019e381c70e92651d7e3b0413084eb11aa36820b1c2fb004600ac0b19294842708642de9389236d029e10a80a683fb0f9c2c8801683c31b4436a853a816710c407a858d2642158c00280b30a6906de8548536834303a42f7418787ce46ba0c1c20f014d0036227800c813f1b2c4f3801f09721f9c469818114820d4c4f3801f0fce12e44698181148229bc369818313ce007c3f384b911a60604520817514de06dc529809f137a28b20c1c175036e53442a69013140104be28891288077005401d81a1005e0be201dc1a103d6078401d812f03063ea401781868307214442687f70e2e465477d89fd0686317c38e8c4f145104be0c182130d961ddc1a78039024204bc421919518be3bea097c7770b9218c432987f70cee09e401c8777069e048400981bd010207f48f0812e807706840f5803b14ed084e2b485530c5907f63568631000629145b7881710263e74a4041a183fa07ac01d821303fa00e400a81eb03c2100c33881a11f522a1410f84a70ac606dc2b48ee8843f06f40fcc01303c906862a6897526a206dc2cb85990a5214cc5978a8503f20682109c8510fee07ac32981e10c6219ca0fec039002a29e40fe8933163e28f20fec1e1030507e61a7893e8307260c428403b8c62107c8ca4015802a3f7c0fc40199f1e0a8a00ac015000a07ac19d8653068e29245eb8a08802b00542a680050de207ac0f084030ce2060c25381b70076006420a85888307157400a403b8de206dc3b690d2802b0cec00281eb07de194c0f08347069607e48648015000627dc5118183148500565248a09146a2a5411282970c0a00543c1827904f600ec13882fb19e600e20fcc7e7080619c425381eb03c23ce20f5c1eb03db29ac0f686d903f107ee1aa827b102107ae0f581f9805e0bba0f5c1eb03f614a40fc41fb83f6155452e41fb94be07ac0f0863112f2205440987171df201d437c8777144e0cec2fa834f037a22c20fcc1f303c907ae37884030ac6100c33884a714c2154c0f08ee90ace297c7bf8f5d097200e4369818102fe28ec0048921144d078620184e508de07ac0f08a5f002611ac0fbc59b03e706f401c41eb88de29ac0f581ed800a29a20f5c46f14d611bc2018a5d09ca157423590c914c62af48bb41e188de078441d8ef908de07ac2fa893305dd07ae237840309ca11ac0028a6b03d617d40de80590b3107ae0028a6b109a1c5c0f0d19514b90776417870c836f1f9c5474135826a2a1451f81b714fa1ad461189fe836f061c54085e70c91061e3288a3f026a2a1429089fe83071acc0ec85ae82e30d6c01c414780722c7c4998a3e826b527c0028a82822b001451a410b8d621acc3578be080d701ac91340ed8db214d412b40b785fe1a2a050c7d51e15027e25c8133030d01e62c5808080e306fc4d24013802600be4998038802714a4017831d0ca2004c04f85110aba3f648648b2b00e201e43ba917727a21e2203cca43050e2f5a038ca4917062f5a009c0130a524f44063401380e2027c8ca883b1df221043f4802f0a52004c28d8a9e802700bc0098c1304fe027c35b852b0a4e144436f870d05f600e42e480b719e501c629482f8805f004c2f0802f03ba14ac293809d0026198c87b85d7013e14a407f841b00f201c417c4079947227e42ef8a5a80e301c42ef8c07148501c66038a02805f14ac293809d0026198c87b809f0a5214442f081b701fe190c0638b2b05f21adc2aa802f11922922017c6671fc6106c31580c505f1004e03c80130a56149c294851127a200bc03885eb021603fc2cc854d05f217140624071802600bc25c852b0a4e027404f8529254a0b4403d80710a9a162c2c6832906fa0dfc2a5834f02ea4c0c1a6889705f22cac809826280e312e42958527013a3dfc7ae85432606028419481710b220d342c0402f897214ac293809d0a5232048af855d00e252f48648f5d0a861a5434d92a524560f1431380a10426143c0e98115005d01e6009852b0a4e02742948a9b1492168432b93d114b201e4640915f0aba3f7c0388a69146a432419d817507de0a5c54a8a090c6e267203cc52927a22a8c5628a49013e1adc29488c91411004e9e885290026292454f8a9b0c9e168404f8a590c6201e4076854d21922a5450484b90a8645d411283ed0c2503b604f85291fee28d435f92210aba29a486483ef08de2c3454a40798a522a7c04f8aa3158a1adc2d18cba80270c3c04f852901da000c3588511035e292c52287a313ee28e436d863322ee20d452190070fee004ca278077137628ec138866d00f103b604f8511000643149e89468813f14a401c89330b4901a614781408073027c4f8806910763be401c80c90a22051c4f5809f13e2275c034883b1e7e21043f487811086414c59089dd224e276c1a1894513de176409a40c9828e27ac06489ed0ca2027c4f889d700d2210c3fb905301da176403b89e904e2450c4ed912703d9)) (q (ReplayFast.packedGroup 6 0x18c1f193bf1c3a042403c8ec5005615bc2c88ec11d8e021c27d8ebf088a4d143f187e50f421d3c3d89347026e0e0402e943508064bfa043c77300c500ae007806307c6059c015407982ce16340154063801e00347038ec31d8e141c1c5808700f24b5c9df8ec100c6387203cc087001a3b0c271800f1c0e3b1404d80791ae1026e4c2870526a22eb2043c00d0a0e0e2c00780871ae2019c4308592810f003476184e3001e381c03cd3bf048a3872028d3bf001d01269df8e1c801f38c4763800f0ade15ec2bc8ec11d860f9c3bd402b836e1dca007c09f001e00347038e3100ca00ac271930326263872015ce3100ca003c763816b001a381c718812d26061dcc0158e1d009222ac75f404987ba07849594035801a381c9918f6b0091003e0f2809e801b003c00681e5008e00d400f400f808e003c01a800d1c624a5c4cb8ddb29663872023c00d1c623b1c2bc8ec30af63b041f380350ade02ea007c035001a38c4763800f0af615d42bc8ec11d8a3b0c0b28186801f00d404d8ec302ca32dc04d8ec3001e01440b280350cf2050a007c00d1c62019404d8ec302ca00d403c8ebf008e021c76083cf252e265c0a1800f1bb63874015904f0066099420181b31b4250d40ff8ebd081a35c41f58926810f0034718806501363b0c2c5800f01363b0c01a800d1c6206ac3af8757252e265c043406581d20194760409b801a14440f2800d1c62056c288803500f23b1c05886cb252e376ca4e84cf1d8a466c75f83d109ce202c3eb87dd0f561ec41d9838125ae026c76040359d8e003471880351d8615e4059809e813703a42408403285900d627e8ebf09f213fc0b280b3001a38c47638035001e026c2bd85751d823b141f3853d0192034c1e682311d79034e0238165001a38c437680cf1d4a2ad400040c981c208bc6b8409b816629bc0588a8d0a5a01e40068e3101923b044f380db1c3a09946d080f30336026c0738e8f01a60de206dc0b313ce003471881951b42036c04d40c989c613f406e8ebe806b00cc01a82331bb502ce0068e310192376c0a980b30b3613f475f8ec10ade138c06ec3cf00f200347188ec70342413c3af84030f564d2498a8ebd070250d2064c0b3001a166c27f8772816700340f2800d1c6201942b7809b89c6026c007c165001a38c40ac81531d4a003c6ed406581c2036c0328d711b4212248a8409b80f200347188ec7087a06aa03cc00d1c623b1c221815f1bb6054c04d856f00f2032403280f109fa162c06e8ebf0166113c0d58da10ebe06543ab808681e300340f2809a81bb032403c809b08863b1c27e858b1d7e113c6d08877048501e601c809b001a110c7638079032a3684224844f1d823afc1ed83c303ca162c7ae4079813615bc0068e3102be376c0a984431c3a041c064806503564b6c3af875700f2021e6ed8e1d020e3b1426a8ebd02f2021c04593371ae10326006809b08863b1c760859b088a081204dc09b0072004404d800d1c623b1c2bd85791d823b0c1f380bb82ca14da04dc00d1c623b1c05d809b1d8615e44f3409b8176110c76384fd1d7e11142278ec11b420f9c04d40bb888600347188ec7027602ec2bd85750af23b047628ec307ce13e4104853d1b4206545b4926d100902ee09d815f08863b1c53780b1151a02ec27e82091d7e36842228ec101e605045b440bb8da6376c2218ec3293a133c76280bb254617647c240bb9d8e3afc282844509764b5c76040b382be376c221800d1c623b1c27e82091d7e368422281951d8238744bd806581ce038406d8e8f1ae236848a892c3084210bc12f400d80ca06f400680c880cb003476180651d823b1c2bb809e80cb01940068ec301fa02ec0788e1d020602cc0c7813d1b42476c0468ddb017a055c08380dc816702ec059410381e23dfc03240f1817603f44be40bb846a163c0bb806580ca4552059c161211501968a38e1d001a3b0c763818f1b42023494b80b300ca02ec76080fd017a376c0838ec302ae023406ed357024902f6a4e818507c2109c45b84a9263a03c205dc577002101967618e1d1b420234059858f00c902ce70e8ddb020e3b149ab916880cb15bc70e8ddb020e3b0c0ab8da11d820f5c06f844922d6231c39c873d08061d0c3e58485024a07aca4e931d08c1003600681bd220a004c006c161017a0034032813d2115019600683e7193a05cc70e8161027e063c0c88ebb00ca476c6ed40659b42023407e83e700ca000412980dd01761ce43a181bf04323a942dd8e5480cb086c4b88ea505ca39ea006c1731c3a02f427e8ebf09c63b1c76083cf088a01940c78da101be4cfc46a800d03521cdc75e83810fca40a49a28ec5016635c4474943480cb3b1c05e84fd1d7e3b0422283cf02e6011c27c84ff09c6058481d911f0056045c6ed803302060db400080eb02323af425b87b306d63a94086815500c904661f1940d0ffa14f2081cec71d7e3b042228ebb06660464081846082330d4c56c40bd82c2050c05e9104820703bca2840bda28e387408c8d710116040c763818f032205ec6d080d9017908267638443089e08167cc8ebe817b027c09a85650179046608c81030046451c70e8ec71736063c0c8817b1b4202340bc875d0e761514963809f026a3b042b280df22d504367528205041608240e58e7b1d1e39540868ebc846b05cc70e40818102) (q (ReplayFast.packedGroup 6 0x5c00380c91c61001e00b802b1b4203646b880df1d8201840078ec3001a381c0038ddb020a052c763879909861d543ef8031283e3b12018c571082d00ae8f380171ae2038c747800d1c0e0dd4752836d0445005e0078ec3002e00ac0318ec0805700ac00b856f001e3b0c0068e07000e376c76387990af215c47188ec501fa02f48d8402b801e3b0c00b8ec70aee3b0407985791c6200343cc8e07000e376c082814b0066010c261874d0ea21d04018872500565274092402b87c200aa018c00f1d86003470380071bb604140a58519024900ae0ff81cb02da021200bc00f1d86003470380071bb604140a58d1d005600c426380171d7e0f4401a87430fb6048c3498522806b001c6ed800d1c0e052c3b187c7006a06ac7184035801e3b0c0038ddb005600c42678ec5006a3b042c7809e806b010401a8e1c8083003c76180171d7e0f44003802b006252740068e071bb604140a580330086019c6d084c30ea21c948b281ca806b11ac0078ec3002e3afc1e881630902121401d84610bf61a0200bc00f1d86001c6ed802b0062133c762949d001a381c98e8403084e10c47608d7107ae00d40208e1d002e1cbc3e3934b090236842218236802f003c761800d1c0e001c6ed814b00661f6c9d280170a4501060829317136e130a01ac007001e00c47618ddb099e0202018c00d1c0e001c8d88dda8057003c0068798802f0c0475283750061003e0068e07000e376c0a5800f0ade005c7188065005606ac3af87610e961d0440e892b09c60bf49918ea48063000410182071cf6010472a402b801e005c71880650ade003470380071bb604140a58033008606ac0d9875f00561d2c760881d0b16138c7638ec509e24e5c75f8ebd263a1224868402b801e005c71880650ade003470380071bb6052c1e78ebf03561d7c3a5881d09c600d200bc1f3001f0fac0078ec1001a381c0038ddb020a052c015816f002e14f427186d9026e1d4c3a887930dda3a9401882e91cf6060c000820b060d00c6153800d1c0e001c6ed814b00863a9483b80a7000203ac10593430efa3af2015c00f1d8238c404f857b1d8d003e01583e7001e00c4718816f01fa05240424031801e032470e800d1c0e00aca0f8d710116001c6ed814b0202138c0ed85351f0202a4201856324da2aa2015cec5005638c404f85751d8d00ae01583e702de3b1429e8f1d173d00ae0b783e7001e38740068e07000e376c0a5853d00563aec0c98da11912138c0fe402b87ce03f403f800d1c0e0b9c752400f801e138c01583e701fa05bc042800d1c0e001c10a80a5044100ae00784e3000e376c0068e071c6246c401580311ae24e542148ec509aa3af2018c00d1c0e001c5ee8dda8057003c271800d1c0e001c6ed8105029604dc3a5875f1c620f9c015922d1ae100ae9ca8f1b1a59003e0fe800f272a35c4763802b006a3afa015ce31001a381c0038ddb020a13c45e992a8801f3b1c76281fd1c6215d400f4007801e01240068e070212003c0038ec1005600c40fe800d1c0e017c76140318e9a00c46d0875900a2479c6b84051801a381c084805280631d4400780071d82059c01880cf1d1d00c639d800f000e3b0407e8167237e06ec73d40078056014470e800701ae003c07d800101de368407a8d710062017476183d700f2110c03e84471d7e0f0c016807b010e4b548df824d03ea39ea043c00f000e03d46b8802b00a2387406b80fb000203bc6d0803100ba3b0c1eb80790886111c75f90d11d7a217439b9029263101e60068e07021245ac39c874f274a4b7c1018ebf1ed639ea033cec3001a381c0848ec70f32112479284c280bb003c00380f51ae203bc6d0807d1d8e112499e80791d89001e028802b001e001c02e91db0b1a044c29a800510090176028800707f21512003cec307ae0034703804300ba05440038d7123ae1d2c0288e1d0212017a003c05d001e001c761800d1c0e05440288e1d0212019c75e91e71b4225fc3a8805f8f32130a02ec0071d86003c0b381ff00be01746b880671d7a021c20189cb1d7e140c76340879686003a02ec1ff001e059c02e840d017e3af202ecec300ba018e2bb8ec680bb017c761800d1c0e014470e8109001e059c763879909861d448ed87b1021a070497f8ebe800f001c76183d71ae20394762840f08d629ec0288e1d262e1ccc3e5848108860034703872f0e9e042401592df1d7e434475e8441099a293a003c46b14f60144015800f000e2d0c8ed8113181d00ae00793bf00563af402e8ec307aa0034703815109c6003c70e81091d8e130c3a887550f621f7c03188fd27fa1334762858f1d82021c5a1840323a6089a043c00f00ba3b0c271800d1c0e38740848ec709861d543ef815100563af41ea806327fa23f42668ec50b1e3b0495b91db0e9a40a43a580431ae2022c20691d701ca043405582cf06ea00fa031c4e300ba3b0c0068e071c3a042476384c30ea2141c0158ebd07aa05440078167008615bc2b885771d8a3b0484583db033a507c0ff8d7110be2bac7478da1013a259202ec02b1d7a138c007800d1c0e4efc02e83dd07ce149c75f8ec11d8e4d3c22287a10fc64d1476291db22b6044c40280af227501763b9800f00f23b140158ebd09c6059c0068e0709f606dc7638ebf0b220e0c76082f3088a1e843f193448057138c007800d1c0e) (ReplayFast.packedGroup 6 0x28a429a90c91dde19a48674037813e014c78d8a2b0ace00bc28b8afb145e1ba41a39482805f28d40178005146d00be0298059146a1bc401c8f19006e28a4017804300ae4de2021ca290de2014c04f8063008628ca02cca3500a6001451b806100c6001451b814f00b1018651a8005146e01840f9805880c328d40028a33013e28a4021ca3700a623bc51580430071014e0298a37022a01940308a25144e027c2298a2880cb520c0308a2500a628dc01d8a330aba52f43558a290d9228bc03294c3007101962cf8a27145615ac25a91750fe63be43e48727127e0bb4891406180a628dc03086e1013d01860298a37022a014c51b855f144e520c1c490dd10a21fdc5198b7d212628ba029c06700a628ac03283f500c228d401c80698a1a520a030d3d100c101960298a2b00ce01a40328a3480d3289c32e806910763be401c81dd290501a651291951451019607b806080a7014c5138069013e01947d44069944e019c51486f10d6e01a451290a32a6901a62b580c1146a5414a4a884e80cf28cc513803b144a019c9e88a2b0ad618bc378865d14521adc86c821d28fa00e2033ca33144e027c51485690d6e15444334065909a1c5c8fb8a2880c7027c51486b70aa2018451585130ace01945128c7b00c501962f38a2f0c6a44c401b88e480c300145148061144e010c78d88e50ac5018e2f38a2e80c3027c2b48a370d6e15442ee8a311ff2213438b906a80bf00dc01c402f808628ac51b802f146623bc3bb809f109a1c5c8ca81bd21de2892017c043145628dc2ee8a31005e017c04f80c12145017e28884b5005e027c06085e7144a3404517402f8d6e159c7ca802f0dfa2892021ca370d6e00dc6098a31008614a404f85511f86014e31e89f4808728dc01b86d30d6e3c6c25c854d0a12546457e8a32806f0d3c3dd8353144500d60658353092e288a017cc471e91006e00d86d30a1206240f281970276002c1be83130036001404f885b062206642b1402b800a00340c0833b043a0026369817f02fa12e4004813322420c3401682010a5a43ac02482d5033a065c1ae8b3f0a1e06b4037802b021e172c312401794b600ec5504011869a00d2007c30d0016003c1bf80491392053c126801106c217e414d8167066e422c4d24011801e0c34005814d06fd003e01c8045068a0cec186800b029a0df41a785dd029a04d42f380050606197c1268bd90f36402c803884710aa2024388893f153a2a442b383571292027c2a6890680170a240028043001600bc0078361069a0122007c02f001600141a680168017002c0078007051e0a340298a508017010c00585f900bd002e02180110056001c147828d00a6003c1448037271a002a01bc0050ede4de42f385f1042620141d48037285d002e1fa862100150046003828f051a014c00880610be21dea030c00f000e0a3c146804300a600142b182cd00bf0fd414486830bce17c400586211672228a008c007051e0a34029802b00221a0c42d405d86a6235a02ac6a300a90146085888480930ddc0038378803f0d6c47140178086001c1bc835b002d003e007828d003e010c024816b00a2456a024c00f000e010c1bc8171051a010c00780170bce2422007c01f001e0594034400f80920d94147828d000e010c029802b000a00e4008805d077e003a02ec05d06ca0a340218289000a1ea412e89b3039e3e441a6404980920d9400f80070512509c0348165227a00e2024c28f0cf6012202ec01f02d601a200fc0070d060e54147828d00a600ac00f4053815a3cba021c28f008500ae147802b008717c403f402b851a0a3c0d885e7038a0a2400385dd0cf619fc015804306f2543c13a922b00a60cb441c81d30121014e491837880870014003802b06f20a3c0e2834d026200ae147828d036205042ee82892a1e17c413a86d30bce07149158e79104604e409d83610256002c0e980931e81005e0028034800f001c0b391a706e607cc07d800702ce070c0518043002e00aa021c0c3000e059c1b9837506da04b40af8691028a0af40214017800e059c1b9837506da3d6c95b812d002e0a7c30340518bce005a021c9d11199001e1b6837500a2010c4e8817306e6001c0668332800f0dd41b9803900a21d9c021800706e60db42e482890c9a087402e8703211e186c3c493bd0029010e02885c900720dcc003836d04ba014c198837500a21d9c07d81b512e20a24326821d000a01748478789008600541db924a80bb0d4c0d7405386ea0dcc01c80510ece09741b681cf10fa3e940e782a500ba046c0d2405186e6001c01c81b500a203ec1ba836d1d620ac402f820f00a606247078edb171613a42788ed718b23b3a029c05106e6001c1ba836d1d620ac401c81f31c42027c0298e0f05022e2a029c37506da3ac41b98007056205540c7805280bf01441b9800706ea0db475882b102aa00e44668173031e3884029cda3011a2162028c05100a60dd41728dd880a3372c1b68de506e60dd43b3929500a1017608b812680a30dcc003805102e636e418d83751bb20db412e833505aa371c1578a2280a70db46f2405186da37946db83750345003e4c7800e805708740154049a1e2025a021cf5b02d101069a98b44806b0874006403389ee0be2018c03b018d00ae1b9800c802f2424096802927820512007ce81131e38341748eac801b)))) (q (q (ReplayFast.packedGroup 6 0x167c016c2ef0cba43742298851147a54744fe4025804a299a015c029003200542ae8701297a281c30c8a671526291c1128f8f0b3e1fbc09a88511f5100a600c83471fe248fc006801514ce027c012c45314e9008e001800c8033003400280190696457c7fb86cb004a18c40118a7117ea01cc035402595263d4453a401980720064006802f000a1b2c01280291f060144499831d0c8600ac138924b06ba032c0688289136900ae126865f0b9202da014c00514ea3fc41a385a4804b00bc0118a71244e205c3f493d2804711ec318848d29122f6c53e8c131521006685586190aba0062006c00d1176001490d8a350c96147484a855f07ea0cec34c86c91e4605d40d78a09152a089414b83230f36414c3b88f0d2422092a006c005001a29241a3819f0071003600680051411003618c8005004618fc53b800d22be344c7ec8ff7153e2a542a68a8d002a11ec35d839b0b6a170409a8c13153500360028a7700460c6451a800d152a33043f98f3f0b4616ca006c00500460c64864855d151a003401c83fb2192157454686c90c8e168c2d9879b0fee009410993e9039218949138665153d0096a46931d07ca489c92583a500422a7a011c00514b10036002800d153e00ec52c8023000a486c51a8a090cb64914a8d8146804700140068a9f0076296445d8a48801b00140068a49003f00f401c400d800a28240028a69063215a48af8a350b46023a003c025037a001c0dc8009001a01240c6835b0972268c78b925100c1003600f836b001200940068007004606d40dc805f0052273c000823d00be2f446a490811aea094c0e3827100564a6200fc36b0012009400680070002008c0da81b90e8e00b4041801f17a200a411e8d751aae0c6c0208a48805b06e40da8085042e0dac011800717a200fc014c041141100960da81bd00460dc413793b50a0e0f7c0da8007037a008c1b3837104de00941a593b5068e00bc95b802900ce062c4c840298b4a027c2e485a31f0600a47784025800e0dc4011826f037a027c1b38025005a24cc17c833b097215a41778f171e3605d42a6806504e20354a5487fb149100b6137809f12661724014c56900ca0bba012c37100460d9c4b34023831e0644003805f0322063c0c48007036a00d41b88025005a4a5c0a1832b0052008c16d91ad1ec201b448f402d808e06440c78007041a46b40168f60808f057c01a802503120dc408882da805b00ac0ce4025836a064401a8371004a063c0c481bd000e06e40178f4d0b9200b47b083a700de04f4023808503e201a2037c143186e04d42b3809e805b001c0c781910312009401685c880db189c0444035806a1724012406984ee3c12023c0830056531c85a402b874219ac0eb86d5077200ac1f580b90a0900b60eb891f0c4e08b40444025800e063c0c88069006a09c40da818904b6012410891ad039a07d419a802d004a00a40e78047000a04b44798316808f004409682dc806b064402481bd013e063c0c48007036a505c13683a1042201b4008830d1656011c020803480db001489d831680d301a4003818f03220dc40178f4d00cf3ac46f282b31cbe4a54136806680d306440c781bd000e06e4034898b07f60fd44cf809f07f6173c76d8da31aea3b4c22485c7233101a60c480c30a963c1434f882a80cf096c1384065825213143f5406180620c72025c6d9063a04d402c86510ace145c025404180c2001c1b8836b00823fc432180711e66018e00181ae80831b64030816d03e6001c031837106d6000417d8317120a440410b821100ca0c7402083f7140d019601786b3000e019438180030f7606ba032c6150b924f5a031c3711eb60dac000913b22be486c1a48b2b22ae0c7401f827b1eea1854138406183e60dc4006806122020c240cf821c80c300e436c816d062e07cc1b8800d000e0bec03082f9165618f43569365190e01b4379406186d61b3489390e70d0209c40e689c480bf09b44e2827080bb210442790de80b71f343e78ef91082437a015c22d0f4e09a4139401b846e02642608f188013002410f8005003654aa004c6d303aa0114004401b800a087c04f801b02ea00bc499802b069e0d74138805d0d72016c37b9519148d01766428a4a8057001400d8175126600ac5508a4b043a0172015c21f013e00ac02dc54d0aa2154ca688a4e8057087c04f802f0d7224cc36984b9000a54ac490817d035e188c152812703a2006c523951910ce17242b493bd1475006e25c801b0055016618e847b018d015e158802e80a7053c0ef84a5094601fa01bc14f0a9a165c2cc84a5006d010e0a780f7062a0c4c07f8ef4806f14cc0a0403594920d04551402f808628cc02b809f005e00dc02980591456145c2b3805b0e1e1c2c32f8039006a09c202dc6ad0ffd016601c8053005e0fec034405780ae28a401b855b144a465441d8ef900b228cc02f877680b300bc01b80531452156c51291951086414c02c8a2b00b6545451740598ab62894514802f106600da02bc053005e1b641fd8f1b008628cc33284930b2616647fe816f0a75010e01780370d5a1bc4328862f0072017c8008933043900de0178053146e00dc84892210aba1a645158a29297a1454519868d219228948bb8a2e806f00bc01b855f144a027c5148f51145e424ca41403780a600dc519802f013e3c6c51585170db2) (ReplayFast.packedGroup 6 0x13c2ec802100c101061a98b79200500de0a7800b006e128c252807f06fe010400782711a1a00e201fcc9104e20d540f6805f0ad624fc42787d5290a180c0288035084614547858663009d00ee42787d5213a13cc097804e803719b42ad927921de504400d9418806f00540a786e303bd00ae343910e8043167c015401f8aa227f200ccbd9201621547e440158032007c0188013002a04d4010802f0bce00f41a98d2900b100862f38020802b0d4c005809f0ace00dc01791210bba016402785b110a221348038f111fe6206c9dd81ed075e0cec00a889128a22cfa01bc03906a600540f68b7b00b100c604f801304e2003c0178039001204d42b3806b06a1007e00f81350bce0044010c30d224201140e2852f00f60084120401f8032027c0098567201a213478887171642179c04f8a03185627f200cc013006e03dc0608135029e002c021837f067600640258ba9149d00660a7800b00860dfc19d85e7006e006400f86b511922ea44fe401f8016053c01b804314e20dfc19d8ba880330a6400c85e70079006601b801f00a60b2400c401f8a220e8c02840198b3e030402589b900a1004e02a803f013e004c00c8031147218ec01d8a470086004c005803f013e00dc0318135003e006451d805506fe179c2ee833b051629143c686fa806300fc04f8013003228ec03181350ad6197402a801f0182291c3178fcb10a21fdc51e86b721b20cec018893906fd00c6186806a803f00fc0f9809e803300fc04f80130032015400f80f9242a00e200fc03f013e07dc00cc03f013e004c2498a470ca201542448a39223a123c24a846b147a4654421883b0fee3be433b877704f200e41a781bd0031004e01f809f00aa292402b8081002611ac2498a470ca200c400f4013807e027c01c81bd00ae28e402a8a4903be004c51e88330269020601c803f013e015c51c8055147600ec52383ef0cba292431d86ad13ee008c09a856b1a8243644a0833b1a7609c202bc039007e027c0408a3b282212241388057148e27dc13d81bd03be004c4d789b10522000202bc03f00ae027a040ca49007e020404f4063807e008c04f403f80aa15bc51e80630d6e00fc09a8567056e12d428987ed00b63c9c02e8a4709ae11ac3ea83971e920ebc0418a390c8a0fd421d89f723ce44ac192883b26b628ea041ca3d007e04d42b380550d6e15bc031805d0faa3d241d787ed1e4e11ac15b8a47100628ec1fd8600807f15bc0d7808314920ce4131808910763be4043803f1e36437451d4087835e28f402a808314920ce413180870d6e27dc035863d213628ec2f393e6811328f402a806b2305020e02a89f70c7a020a043c56f00c628f402a8a4700de18bc5248f830189020e2b78a3d1f06018c062805480af021451d93d1026a01540608a490d5a3ea4426871700ae08a44fb4057a7a204d451e805501822924356833b0a2a12d43018397010a28ec7d4884f0f9e1fa426e808300ae1b7a042c0b52909020e13180550d5a180c1cb8a3d0a2a501425a84df09b9020601181351f52213ca4a8a3c8063020436c80310006020c017833b04c628e451e919528d2210441d87cf0fd23be404380850269021e15484df28090216328870d0d5a304c2344083854e01aa040c00300a901f601c80031266015203cc05f0d7a2922039cf15230627f2038c62f2a1a04740f7900712de20d42be890a80df002401c401580160d742ee82f4800b00141fc858d002900169818004802b059c8d38544800b001400a4011800a0042019c0050065005e002801680db001417c406b800a0872034c005023d019e00288d280cb00142f24063800a2e8a030c00510ad017e0028aa280b300145054055800a292a028c00514f1013e0028a9c8097001452d4047800a2a82020c005069900fe0028562807b001454b4035812a2692016c00526c900a62b3802880571aec305402986a64eec789870e804b3be487f87268047087c01c402183c62a240f4401f8c5e013a00cc07f06f900561fc88d2801b060401c40058d1a00141388015001a457c01789f900320e1451c4019803e003600a8a57000a09c432f89f904f601dc31988130f2e3be41aa8a3903ba00e2002c015000a00640638019001a00840178015068e424c8718a550d363fc417f89f914ae07644a34019803208ac1ac8c44803300142d2800500460c740068021005e006404f8f830abe00942b394d1026900967e5884f0fd22512011c00d0032027c0029503058a16947cd916121b90086893921b002a001406340198aba0054011801914720d1c4684019917606bc3d14015801a005403180150d360d1c5598038802b00648498019215a0064006809f004216840148015004a00ac2eb884f21ba2992015c015001a027c00c80250bae30fc53940298042168400680050052304c01a4029813e04d429a876d0ace34da010c09f0032191c201800d000a00e4015863f005a0fec010803d026a159c014803f04e219b43f580552496232c0d3403f826a159c00681e7005e3b542a6804a807b304c068887f04e2169418e805917b607ec522402187f6191c3328625007a3c1c068817f00421b1ca169078807b027c00680ed026900b6006809f000a00b201ac2e3148900ae0028b2a8053291c11d8a3c803300a400c800d000a00ac04f803514e2114c5314035813e)) (q (ReplayFast.packedGroup 5 0xd0c0078074802b001401c400980da000600086d3002a0022007c09f003e0162005c341004d00260048a74800f030c00386e50252492c14e85008013011c00585510d6e002425a85130ace250c01d87ed00ba3c9c3ea80e909ea041400782950f29003e02e8025104220ec0154009950200e449980090639002e04f8039126606f40fc8000800b24cc000c0010269000e03e805e8003004c002800b0002016450389fd0efe27e2000c00300220c340058005002608940008047002e19445eb8825067605d478b86a70d3e01349bc400180060004008830d0026177c1388039037a05740f24003800a004c18e8b2b000601e2005c00b00da00140058047002601640008021163e21443fb801b00ee09c2005c0050026002c4fe86bd14e9002e00986b71846002c00980050d6e12d450385fd0eee529c14c884f109a51e440f80690b3e1764501400b9656003c009400580320014005806c803300dc000400b8026002c2d2800f86820dba005c9fd141220cc4fc40058002004c64880c1093a5214042860304e200d401f842306aa177c2b98663295228244fd8515140a213c2b580a080030004002801300160f1c611400b80da00060028001013e002c0078013008e49143048299109e00640279117096a014200cd24510a219442ec89590079003e00580051846004a005c005013e004c005800f007a1aec028400f802600141128001001e011c32888250032027c0078001008e491403280130d0e0014112865110a2203400e806b0c110076922884f0faa159c00e8fbd00a10076153924510a2401c2d586d9003a1b043b0802909d6176440d804e80534914429871b0ace161c2c2847f17890076084924510a61c6c42787d50f9e159c24685131e92170c2c3838708fe11f45e287950ec20e7c1af40198002003c0238013000a0894328809f248a213c3ea85670a9a01442898825003207b478585d9009d00660ba945c801f004c002809f00170d0401440058002027c02c8a0711de27f2000c041001e000402c8a090d6a179c5014001813e004c016833b006601ac00c8567002a002c1a9870f061a000459f86a10da2012411e8f2100d20d7400e8005213a2eb41d78498805b00a4009400f813e004c0168271001e00a400cc013006200ca007c0410026282400c800f00d500b6020809f00260a240218059141217f412c85e70ace0cec0358475167e00b489840438512027c009804300660d042b385e7201a000401e8851047e08e491c4043802600a404f40418006004a01dc5510d6e016c26d4021802601640f68225008201ac028801306a624fc4278225008215ac25a803b0762) (q (ReplayFast.packedGroup 2 0x24cc00440018072001401c800106b60482000c0390006004400080131656002c00382ef0cba1482001c015001a01bc001400d801e20ec77c800d163e004a006c02309720034033400f8c5e008c04f91f7002e00bc0078072802f005c011809f01860a6c8938339100e09c453b807114e5005e03785a4801f) (ReplayFast.packedGroup 0 0x1c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35223 : (runProg 6 (evenMask 217) (s35223,get4 s35223 0) p35223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h63 h64 h78 h86 h91 h96 h106 h109 h111 h116 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5525,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2721 53),Z7242,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3995 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R (R Z4872 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,Z5796,Z2052,Z2052⟩,⟨Z2901,Z7601,Z2901,Z2901⟩⟩,⟨⟨Z384,(R Z4161 u86 86),Z384,Z384⟩,⟨(R u27 Z1403 27),(R (R Z5012 u15 15) u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2230,Z6466,Z2230,Z2230⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u109 Z641 109),Z4477,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,(R Z5175 u86 86),Z1659,Z1659⟩,⟨Z2469,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2469,Z2469⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4782 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1954,Z5555,Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4024 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R Z4899 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z6002,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,Z4197,Z440,Z440⟩,⟨(R Z1471 u61 61),(R Z5049 u15 15),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2266,Z6581,Z2266,Z2266⟩,Z3352⟩,⟨⟨(R Z755 u111 111),(R Z4574 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1736,Z5256,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7000 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,(R (R Z4819 u14 14) u78 78),Z1092,Z1092⟩,⟨Z1976,Z5677,Z1976,Z1976⟩,⟨(R u117 Z2780 117),Z7492,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z315,(R (R Z4044 u14 14) u78 78),Z315,Z315⟩,⟨Z1316,(R Z4928 u15 15),Z1316,Z1316⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6186,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2972,(R (R Z7758 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z541,Z4258,Z541,Z541⟩,⟨Z1509,(R Z5079 u86 86),Z1509,Z1509⟩,⟨(R u109 Z2330 109),(R (R (R Z6705 u64 64) u111 111) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3413⟩,⟨⟨(R u96 Z804 96),Z4677,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1808,(R Z5330 u106 106),Z1808,Z1808⟩,⟨Z2611,Z7087,Z2611,Z2611⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3950,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,(R (R Z4852 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z5748,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2822 53),Z7540,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4124 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1342 27),(R Z4973 u15 15),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2162,Z6330,Z2162,Z2162⟩,⟨(R (R Z3076 u52 52) u59 59),(R (R (R Z7816 u64 64) u111 111) u128 128),(R (R Z3076 u52 52) u59 59),(R (R Z3076 u52 52) u59 59)⟩⟩,⟨⟨(R u68 Z577 68),Z4373,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5136 u86 86),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2388,Z6798,Z2388,Z2388⟩,Z3470⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4740 u14 14) u15 15) u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1857 68),(R Z5376 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2699 116),Z7139,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u53 Z2726 53),Z7257,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4004 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R (R Z4884 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨(R u57 Z2917 57),Z7634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),(R (R Z5019 u15 15) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2238 u111 111),(R (R Z6489 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3209 u125 125)⟩,⟨⟨Z732,Z4498,Z732,Z732⟩,⟨(R u1 Z1677 1),Z5201,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2478 u64 64),Z6910,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5568,Z1963,Z1963⟩,⟨(R (R u117 Z2752 117) u125 125),Z7428,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4029 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1290,(R (R Z4909 u15 15) u86 86),Z1290,Z1290⟩,⟨Z2078,Z6054,Z2078,Z2078⟩,⟨(R (R u121 Z2945 121) u125 125),Z7698,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4214 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1476,(R Z5061 u86 86),Z1476,Z1476⟩,⟨Z2274,Z6630,Z2274,Z2274⟩,Z3359⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4581 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),(R Z5275 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R Z4823 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1986,Z5694,Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z7513,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z323,(R Z4058 u15 15),Z323,Z323⟩,⟨Z1325,(R Z4933 u15 15),Z1325,Z1325⟩,⟨Z2141,(R Z6222 u111 111),Z2141,Z2141⟩,⟨(R u121 Z2977 121),Z7771,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R Z4274 u106 106),Z546,Z546⟩,⟨Z1533,(R Z5103 u86 86),Z1533,Z1533⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6730 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3420⟩,⟨⟨(R u65 Z843 65),Z4686,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5352,Z1816,Z1816⟩,⟨(R Z2639 u59 59),Z7098,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z3975 u14 14) u15 15) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1174,(R (R Z4856 u14 14) u78 78),Z1174,Z1174⟩,⟨(R Z2029 u111 111),(R Z5768 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2844 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4133 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1349 27),(R (R Z4992 u15 15) u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2196,Z6362,Z2196,Z2196⟩,⟨(R u116 Z3093 116),(R Z7837 u111 111),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4381 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R Z5146 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u63 Z2409 63),Z6825,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3493⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4745 u14 14) u15 15) u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5380 u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2704 116),(R (R Z7162 u64 64) u128 128),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z4772 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨(R u53 Z2735 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R Z4889 u14 14) u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2062,Z5845,Z2062,Z2062⟩,⟨(R u57 Z2928 57),Z7652,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,(R Z5026 u15 15),Z1436,Z1436⟩,⟨Z2242,Z6501,Z2242,Z2242⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z737,Z4506,Z737,Z737⟩,⟨(R u65 Z1698 65),(R Z5225 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R (R Z6945 u64 64) u128 128),Z2498,Z2498⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4794 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5582,Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4034 u14 14) u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1300,(R (R Z4914 u15 15) u86 86),Z1300,Z1300⟩,⟨Z2082,(R (R Z6098 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2949 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4228,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5066 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z6654,Z2285,Z2285⟩,Z3376⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4605,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,Z5295,Z1782,Z1782⟩,⟨(R Z2583 u52 52),Z7038,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R (R Z4840 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1998,(R Z5710 u106 106),Z1998,Z1998⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7523,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z330,(R Z4085 u15 15),Z330,Z330⟩,⟨Z1330,(R (R Z4942 u15 15) u106 106),Z1330,Z1330⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u121 Z3027 121),(R Z7784 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4286,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1564 27),(R Z5111 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2360,(R (R Z6747 u64 64) u128 128),Z2360,Z2360⟩,Z3427⟩,⟨⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z5357,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2649 116),Z7114,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z2035,(R Z5774 u106 106),Z2035,Z2035⟩,⟨Z2859,Z7579,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R Z4143 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1358 27),(R Z4999 u15 15),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨Z3158,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),Z4393,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1644 96),(R (R Z5152 u86 86) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2455,(R (R Z6847 u64 64) u128 128),Z2455,Z2455⟩,Z3531⟩,⟨⟨Z944,(R (R (R Z4749 u14 14) u15 15) u78 78),Z944,Z944⟩,⟨(R u117 Z1900 117),Z5398,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2709 116),Z7191,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4777 u14 14) u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1948,(R Z5545 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2740 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4014 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4894 u14 14) u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2067,Z5970,Z2067,Z2067⟩,⟨(R u121 Z2933 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4178 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5039 u15 15),Z1447,Z1447⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,Z3335⟩,⟨⟨Z745,(R Z4556 u106 106),Z745,Z745⟩,⟨Z1723,Z5233,Z1723,Z1723⟩,⟨(R (R Z2504 u111 111) u128 128),Z6978,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z4814 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1972,(R Z5665 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R (R Z4040 u14 14) u78 78),Z281,Z281⟩,⟨Z1311,(R Z4923 u15 15),Z1311,Z1311⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6126,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2953 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z523,Z4242,Z523,Z523⟩,⟨(R Z1499 u125 125),(R Z5074 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u106 106),(R Z6678 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3385⟩,⟨⟨(R u96 Z792 96),Z4656,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1799,Z5303,Z1799,Z1799⟩,⟨(R u116 Z2600 116),(R (R Z7067 u64 64) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3926,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1153,(R (R Z4846 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2009,Z5738,Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z7532,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4108 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R Z4968 u15 15),Z1337,Z1337⟩,⟨Z2158,Z6302,Z2158,Z2158⟩,⟨Z3052,(R (R Z7793 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4298,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1581 96),(R Z5129 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2371 u14 14) u45 45),Z6781,(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,Z3443⟩,⟨⟨Z882,(R (R (R Z4734 u14 14) u15 15) u78 78),Z882,Z882⟩,⟨(R u68 Z1848 68),Z5367,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2694 116),(R (R Z7127 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3986 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1182,Z1182⟩,⟨Z2042,(R Z5779 u106 106),Z2042,Z2042⟩,⟨(R u116 Z2891 116),Z7588,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4150 u86 86) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5005 u15 15),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2219,(R (R Z6446 u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z4406,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5161 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2461,(R (R Z6868 u64 64) u128 128),Z2461,Z2461⟩,Z3539⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4756 u14 14) u78 78) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),Z5405,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2715 116),Z7223,(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z5526,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7244,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3996 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2053,Z5797,Z2053,Z2053⟩,⟨(R u116 Z2904 116),(R (R Z7604 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z387,(R Z4162 u86 86),Z387,Z387⟩,⟨(R u27 Z1404 27),(R (R Z5015 u15 15) u106 106),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u109 Z644 109),Z4486,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),(R Z5179 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6892,Z2472,Z2472⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z4785 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨(R u117 Z2747 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R (R Z4025 u14 14) u78 78),Z225,Z225⟩,⟨(R u121 Z1280 121),(R (R Z4901 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨(R u121 Z2942 121),Z7689,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4198,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1472 u61 61),(R Z5052 u15 15),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2267,(R (R Z6597 u64 64) u128 128),Z2267,Z2267⟩,Z3353⟩,⟨⟨(R Z756 u111 111),(R Z4576 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1744,Z5261,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z4820 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨(R u117 Z2781 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z316,(R (R Z4052 u15 15) u86 86),Z316,Z316⟩,⟨Z1317,(R Z4930 u15 15),Z1317,Z1317⟩,⟨Z2137,Z6206,Z2137,Z2137⟩,⟨(R u121 Z2973 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4266,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,(R Z5081 u86 86),Z1518,Z1518⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3415⟩,⟨⟨(R Z806 u78 78),Z4678,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1813,Z5331,Z1813,Z1813⟩,⟨Z2613,Z7090,Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3966,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1165,(R (R Z4853 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2026,(R Z5754 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2833 117),Z7542,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4125 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1343 27),(R Z4975 u15 15),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2189,(R (R Z6346 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u116 Z3086 116),(R (R Z7822 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u68 Z580 68),Z4374,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1633 96),(R (R Z5138 u86 86) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6805 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3471⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),(R Z5377 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2700 116),(R Z7142 u111 111),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,(R Z5532 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z7259,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4005 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1218,(R (R Z4885 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2059,Z5811,Z2059,Z2059⟩,⟨(R u57 Z2918 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4166 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1432 96),(R Z5022 u15 15),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,(R (R Z6490 u64 64) u128 128),Z2239,Z2239⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z733,Z4502,Z733,Z733⟩,⟨(R u65 Z1689 65),Z5204,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,(R (R Z6916 u64 64) u128 128),Z2491,Z2491⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z4790 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,Z5569,Z1964,Z1964⟩,⟨Z2753,(R (R Z7433 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z251,(R (R Z4030 u14 14) u78 78),Z251,Z251⟩,⟨Z1291,(R (R Z4910 u15 15) u86 86),Z1291,Z1291⟩,⟨Z2079,Z6074,Z2079,Z2079⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩,⟨⟨(R Z487 u78 78),Z4218,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R Z5062 u86 86),Z1479,Z1479⟩,⟨Z2275,Z6634,Z2275,Z2275⟩,Z3372⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4583 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1763 u106 106),Z5278,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R (R Z7030 u64 64) u128 128),Z2560,Z2560⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z4824 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1988,Z5696,Z1988,Z1988⟩,⟨(R u117 Z2787 117),Z7514,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,(R Z4066 u15 15),Z327,Z327⟩,⟨Z1326,(R Z4934 u15 15),Z1326,Z1326⟩,⟨Z2145,(R (R Z6230 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u121 Z2979 121),(R Z7773 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4275 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1539 96),(R Z5104 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6733,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3422⟩,⟨⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5353 u106 106),Z1818,Z1818⟩,⟨(R u116 Z2645 116),(R (R Z7106 u64 64) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3976 u14 14) u15 15) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1175,(R (R Z4857 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2030,(R Z5769 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4134 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1352 27),(R Z4993 u15 15),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨Z3094,(R (R Z7839 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z587 68),(R Z4382 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1638 96),(R (R Z5148 u86 86) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u63 Z2418 63),(R (R Z6828 u64 64) u128 128),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3527⟩,⟨⟨Z917,(R (R (R Z4746 u14 14) u15 15) u78 78),Z917,Z917⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5383,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2705 116),(R (R Z7169 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4773 u14 14) u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1942,Z5539,Z1942,Z1942⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7289 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z4890 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2064,Z5848,Z2064,Z2064⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R Z7659 u64 64) u128 128),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4173 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1438 96),(R Z5027 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2243,(R (R Z6529 u64 64) u128 128),Z2243,Z2243⟩,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z739,Z4529,Z739,Z739⟩,⟨(R u65 Z1700 65),Z5226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6950,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z4795 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,Z5660,Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z7453,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4036 u14 14) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1302,(R (R Z4915 u15 15) u86 86),Z1302,Z1302⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4230,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1496 u125 125),(R Z5067 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2287,(R Z6662 u111 111),Z2287,Z2287⟩,Z3380⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4613,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1787,Z5296,Z1787,Z1787⟩,⟨(R Z2584 u52 52),Z7042,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3885,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,(R (R Z4842 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2001,(R Z5713 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2809 53),Z7526,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z332,(R Z4096 u15 15),Z332,Z332⟩,⟨Z1331,(R Z4945 u15 15),Z1331,Z1331⟩,⟨Z2152,(R (R Z6290 u64 64) u128 128),Z2152,Z2152⟩,⟨(R u121 Z3028 121),(R (R Z7786 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4288,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5113 u86 86),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2362,(R (R Z6763 u64 64) u128 128),Z2362,Z2362⟩,Z3428⟩,⟨⟨Z859,Z4721,Z859,Z859⟩,⟨(R u4 Z1831 4),Z5358,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R (R Z7117 u64 64) u128 128),Z2658,Z2658⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3982 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1179,Z1179⟩,⟨Z2036,(R Z5775 u106 106),Z2036,Z2036⟩,⟨(R (R Z2880 u52 52) u64 64),Z7582,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4144 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z5000 u15 15),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R Z2210 u59 59),Z6413,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4397,Z595,Z595⟩,⟨(R u96 Z1646 96),(R (R Z5153 u86 86) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2456,(R Z6853 u111 111),Z2456,Z2456⟩,Z3533⟩,⟨⟨Z956,(R (R (R Z4751 u14 14) u78 78) u86 86),Z956,Z956⟩,⟨(R u117 Z1903 117),Z5399,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2710 116),(R (R Z7201 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z4778 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,(R Z5547 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2741 117),Z7344,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4016 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R (R Z4895 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5974,Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R Z7679 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4181 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,(R Z5040 u15 15),Z1450,Z1450⟩,⟨Z2254,Z6550,Z2254,Z2254⟩,Z3337⟩,⟨⟨Z748,(R Z4565 u106 106),Z748,Z748⟩,⟨Z1729,Z5247,Z1729,Z1729⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z4815 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1973,(R Z5668 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4041 u14 14) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1312,(R Z4925 u15 15),Z1312,Z1312⟩,⟨(R u121 Z2123 121),Z6130,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z526,Z4245,Z526,Z526⟩,⟨Z1500,(R Z5076 u86 86),Z1500,Z1500⟩,⟨(R Z2292 u106 106),(R (R Z6685 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3386⟩,⟨⟨Z793,Z4665,Z793,Z793⟩,⟨Z1802,Z5305,Z1802,Z1802⟩,⟨(R u116 Z2601 116),Z7071,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3934 u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1155,(R (R Z4847 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2010,Z5741,Z2010,Z2010⟩,⟨(R u53 Z2819 53),Z7533,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4113 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1338,(R (R Z4969 u15 15) u106 106),Z1338,Z1338⟩,⟨Z2159,Z6306,Z2159,Z2159⟩,⟨(R (R (R Z3073 u52 52) u59 59) u64 64),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R (R Z3073 u52 52) u59 59) u64 64),(R (R (R Z3073 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4302,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1582 96),(R Z5131 u86 86),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2376 109),Z6787,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3445⟩,⟨⟨Z888,(R (R (R Z4735 u14 14) u15 15) u78 78),Z888,Z888⟩,⟨(R u68 Z1851 68),Z5369,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2696 116),(R (R Z7136 u64 64) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3988 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R (R Z4869 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2044,(R Z5781 u106 106),Z2044,Z2044⟩,⟨(R u116 Z2892 116),(R (R Z7596 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4151 u86 86) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5006 u15 15),Z1394,Z1394⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,(R Z3183 u61 61)⟩,⟨⟨Z637,Z4413,Z637,Z637⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5172 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2463,(R (R Z6873 u64 64) u128 128),Z2463,Z2463⟩,Z3540⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4757 u14 14) u78 78) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5408,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u116 Z2716 116),(R (R Z7226 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,Z5528,Z1928,Z1928⟩,⟨(R u53 Z2724 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4001 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1215,(R (R Z4874 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2055,Z5798,Z2055,Z2055⟩,⟨(R Z2909 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4163 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1409,(R (R Z5016 u15 15) u106 106),Z1409,Z1409⟩,⟨(R Z2236 u111 111),Z6474,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u109 Z645 109),Z4490,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u1 Z1668 1),(R Z5185 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2475 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R Z4787 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z5557,Z1959,Z1959⟩,⟨(R u117 Z2748 117),Z7403,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,(R (R Z4026 u14 14) u78 78),Z228,Z228⟩,⟨(R Z1282 u91 91),(R (R Z4905 u15 15) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2076,(R (R Z6026 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u121 Z2943 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4206,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1473 u61 61),(R Z5057 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2268,Z6602,Z2268,Z2268⟩,Z3355⟩,⟨⟨(R Z757 u111 111),(R Z4577 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1760 u106 106),Z5266,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R (R Z4821 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1982,Z5690,Z1982,Z1982⟩,⟨(R u117 Z2782 117),Z7504,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z317,(R Z4054 u15 15),Z317,Z317⟩,⟨Z1319,(R Z4931 u15 15),Z1319,Z1319⟩,⟨Z2138,Z6210,Z2138,Z2138⟩,⟨(R u121 Z2974 121),(R (R Z7765 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4268,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1527 96),(R Z5083 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6716,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3417⟩,⟨⟨(R u1 Z814 1),Z4682,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5333,Z1814,Z1814⟩,⟨(R (R Z2634 u52 52) u59 59),Z7091,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3973 u14 14) u15 15) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1169,(R (R Z4854 u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z2027 u111 111),(R Z5757 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2835 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4126 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1346 27),(R Z4977 u15 15),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2190,Z6350,Z2190,Z2190⟩,⟨Z3088,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z581 68),Z4377,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1634 96),(R Z5141 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2406,Z6809,Z2406,Z2406⟩,Z3472⟩,⟨⟨Z914,(R (R (R Z4742 u14 14) u15 15) u78 78),Z914,Z914⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5378 u106 106),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2701 116),(R (R Z7144 u64 64) u128 128),(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z4768 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z7261,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4006 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R Z4886 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2060,Z5838,Z2060,Z2060⟩,⟨(R u57 Z2926 57),Z7644,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),(R Z5023 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2240 u111 111),Z6493,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z734,Z4504,Z734,Z734⟩,⟨(R u65 Z1692 65),Z5223,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,(R (R Z6931 u64 64) u128 128),Z2493,Z2493⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z4792 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5573,Z1965,Z1965⟩,⟨(R u53 Z2754 53),Z7436,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4032 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1296,(R (R (R Z4911 u15 15) u86 86) u106 106),Z1296,Z1296⟩,⟨Z2080,Z6078,Z2080,Z2080⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4220,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1481,(R (R Z5063 u86 86) u106 106),Z1481,Z1481⟩,⟨Z2276,(R Z6642 u111 111),Z2276,Z2276⟩,Z3373⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4584 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1764 u106 106),Z5292,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2581 u52 52),(R (R Z7033 u64 64) u128 128),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R (R Z4838 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1990,Z5703,Z1990,Z1990⟩,⟨Z2806,Z7517,Z2806,Z2806⟩⟩,⟨⟨Z328,(R Z4073 u15 15),Z328,Z328⟩,⟨Z1327,(R Z4935 u15 15),Z1327,Z1327⟩,⟨Z2147,Z6234,Z2147,Z2147⟩,⟨(R u121 Z2981 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4276 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5108 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2348,Z6734,Z2348,Z2348⟩,Z3424⟩,⟨⟨(R u65 Z849 65),Z4713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z5354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2646 116),Z7108,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1176,Z1176⟩,⟨Z2032,(R Z5770 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z7569,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4141 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1353 27),(R Z4995 u15 15),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2200,Z6378,Z2200,Z2200⟩,⟨(R u116 Z3098 116),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u68 Z589 68),Z4385,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),(R (R Z5150 u86 86) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6830,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3528⟩,⟨⟨(R u27 Z928 27),(R (R (R Z4747 u14 14) u15 15) u78 78),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1871,Z5386,Z1871,Z1871⟩,⟨(R u116 Z2706 116),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z5540,Z1945,Z1945⟩,⟨(R u117 Z2737 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4891 u14 14) u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2065,Z5853,Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4174 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R Z5036 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2245,(R (R Z6530 u64 64) u128 128),Z2245,Z2245⟩,Z3323⟩,⟨⟨Z742,Z4545,Z742,Z742⟩,⟨Z1706,Z5228,Z1706,Z1706⟩,⟨(R Z2502 u111 111),(R (R Z6958 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R Z4796 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1970,Z5661,Z1970,Z1970⟩,⟨(R u53 Z2758 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4037 u14 14) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1305,(R (R Z4917 u15 15) u86 86),Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,Z4232,Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5069 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2289 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3382⟩,⟨⟨(R u96 Z790 96),Z4650,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1790,Z5298,Z1790,Z1790⟩,⟨Z2585,Z7044,Z2585,Z2585⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3886,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1146,(R (R Z4843 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2004,(R Z5715 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2810 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z333,(R Z4097 u15 15),Z333,Z333⟩,⟨Z1335,(R Z4950 u15 15),Z1335,Z1335⟩,⟨Z2154,Z6294,Z2154,Z2154⟩,⟨(R u121 Z3039 121),(R Z7788 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u63 Z1568 63),(R Z5127 u86 86),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2365,Z6767,Z2365,Z2365⟩,Z3430⟩,⟨⟨Z864,Z4722,Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z5363 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3984 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1180,Z1180⟩,⟨Z2038,(R Z5776 u106 106),Z2038,Z2038⟩,⟨(R (R Z2881 u52 52) u64 64),Z7584,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4147 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R Z5002 u15 15) u106 106),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R Z2212 u59 59),Z6422,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨(R u96 Z1649 96),(R (R Z5155 u86 86) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2458,(R (R Z6855 u64 64) u128 128),Z2458,Z2458⟩,Z3534⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4752 u14 14) u78 78) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5401,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u116 Z2713 116),Z7206,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4780 u14 14) u78 78),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1950,(R Z5549 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2742 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4022 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R (R Z4896 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z5986,Z2070,Z2070⟩,⟨(R u121 Z2936 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4182 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),(R Z5042 u15 15),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2256,(R (R Z6565 u64 64) u128 128),Z2256,Z2256⟩,Z3341⟩,⟨⟨(R Z753 u111 111),(R Z4566 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1734,Z5251,Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z6983,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1090,Z1090⟩,⟨Z1974,(R Z5670 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4042 u14 14) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1313,(R Z4926 u15 15),Z1313,Z1313⟩,⟨(R u121 Z2125 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z532,Z4246,Z532,Z532⟩,⟨Z1505,(R Z5077 u86 86),Z1505,Z1505⟩,⟨(R Z2294 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3390⟩,⟨⟨(R u96 Z794 96),Z4668,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1803,Z5308,Z1803,Z1803⟩,⟨(R u116 Z2602 116),(R (R Z7081 u64 64) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3935 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1156,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1156,Z1156⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z7536 u111 111),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4116 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,(R Z4970 u15 15),Z1339,Z1339⟩,⟨Z2160,Z6310,Z2160,Z2160⟩,⟨(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R Z7807 u64 64) u128 128),(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R (R Z3074 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4305,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1587 96),(R Z5133 u86 86),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u109 Z2377 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3446⟩,⟨⟨Z892,(R (R (R Z4737 u14 14) u15 15) u78 78),Z892,Z892⟩,⟨(R u68 Z1853 68),(R Z5373 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2697 116),Z7137,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3993 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R (R Z4870 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2047,(R Z5783 u106 106),Z2047,Z2047⟩,⟨Z2895,Z7597,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4152 u86 86) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1396 27),(R Z5009 u15 15),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2224,Z6454,Z2224,Z2224⟩,Z3203⟩,⟨⟨(R u109 Z638 109),Z4414,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5173 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2465,(R (R Z6877 u64 64) u128 128),Z2465,Z2465⟩,Z3550⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),Z5521,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u116 Z2717 116),Z7234,(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4764 u14 14) u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1929,Z5529,Z1929,Z1929⟩,⟨(R u53 Z2725 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,(R (R Z4002 u14 14) u78 78),Z175,Z175⟩,⟨(R u96 Z1216 96),(R (R Z4883 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,Z5799,Z2056,Z2056⟩,⟨(R u57 Z2916 57),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4164 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),(R (R Z5017 u15 15) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2237 u111 111),Z6478,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z646 u78 78),Z4497,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5188 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),Z6904,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z4788 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z5566,Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4028 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1288,(R (R Z4907 u15 15) u86 86),Z1288,Z1288⟩,⟨Z2077,Z6042,Z2077,Z2077⟩,⟨(R u121 Z2944 121),Z7697,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z464,Z4210,Z464,Z464⟩,⟨Z1474,(R Z5059 u86 86),Z1474,Z1474⟩,⟨Z2273,(R (R Z6626 u64 64) u128 128),Z2273,Z2273⟩,Z3357⟩,⟨⟨Z758,(R Z4578 u106 106),Z758,Z758⟩,⟨Z1761,(R Z5273 u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R (R Z4822 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1984,Z5691,Z1984,Z1984⟩,⟨(R u117 Z2784 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z321,(R Z4056 u15 15),Z321,Z321⟩,⟨Z1322,(R Z4932 u15 15),Z1322,Z1322⟩,⟨Z2140,Z6214,Z2140,Z2140⟩,⟨(R u121 Z2976 121),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4270,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1530 96),(R Z5084 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6719,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3418⟩,⟨⟨(R u65 Z840 65),Z4685,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5336,Z1815,Z1815⟩,⟨(R (R Z2635 u52 52) u59 59),(R (R Z7094 u64 64) u128 128),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z3974 u14 14) u15 15) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1172,(R (R Z4855 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z2028 u111 111),(R Z5759 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2836 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4128 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1347 27),(R Z4991 u15 15),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨(R u116 Z3092 116),(R (R Z7836 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u68 Z583 68),Z4378,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1635 96),(R Z5144 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u63 Z2407 63),Z6823,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3475⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4744 u14 14) u15 15) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5379 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2703 116),(R (R Z7151 u64 64) u128 128),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R Z4770 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z5536,Z1939,Z1939⟩,⟨(R u53 Z2732 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4008 u14 14) u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1228 96),(R (R Z4887 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2061,Z5843,Z2061,Z2061⟩,⟨(R u57 Z2927 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4171 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1435,(R Z5024 u15 15),Z1435,Z1435⟩,⟨(R Z2241 u111 111),Z6494,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z736,Z4505,Z736,Z736⟩,⟨(R u65 Z1694 65),Z5224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z6934,Z2495,Z2495⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4793 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5575,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z258,(R (R Z4033 u14 14) u78 78),Z258,Z258⟩,⟨Z1299,(R (R Z4912 u15 15) u86 86),Z1299,Z1299⟩,⟨Z2081,Z6086,Z2081,Z2081⟩,⟨(R u57 Z2948 57),(R Z7702 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4226,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R Z5064 u86 86),Z1487,Z1487⟩,⟨Z2278,(R (R Z6650 u64 64) u128 128),Z2278,Z2278⟩,Z3375⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4597,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1765,Z5294,Z1765,Z1765⟩,⟨(R Z2582 u52 52),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1134,Z1134⟩,⟨Z1995,Z5705,Z1995,Z1995⟩,⟨(R u53 Z2807 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z329,(R (R Z4081 u15 15) u106 106),Z329,Z329⟩,⟨Z1328,(R Z4940 u15 15),Z1328,Z1328⟩,⟨Z2149,Z6254,Z2149,Z2149⟩,⟨(R Z2998 u106 106),(R (R Z7781 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z554 4),Z4278,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R Z5109 u86 86),Z1553,Z1553⟩,⟨Z2359,Z6739,Z2359,Z2359⟩,Z3425⟩,⟨⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z5356,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2648 116),Z7109,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1177,Z1177⟩,⟨Z2033,(R Z5772 u106 106),Z2033,Z2033⟩,⟨(R Z2857 u127 127),(R (R Z7577 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4142 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1355 27),(R Z4997 u15 15),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2202,(R (R Z6398 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z3101 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4386,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1643 96),(R (R Z5151 u86 86) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,(R (R Z6838 u64 64) u128 128),Z2454,Z2454⟩,Z3530⟩,⟨⟨(R u27 Z935 27),(R (R (R Z4748 u14 14) u15 15) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1874 53),Z5397,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2707 116),(R (R Z7187 u64 64) u128 128),(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4775 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1946,(R Z5544 u106 106),Z1946,Z1946⟩,⟨(R u117 Z2738 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4013 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z4892 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,Z5855,Z2066,Z2066⟩,⟨(R u121 Z2932 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4176 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1444 u91 91),(R Z5038 u15 15),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2248,Z6538,Z2248,Z2248⟩,Z3331⟩,⟨⟨Z743,(R Z4553 u106 106),Z743,Z743⟩,⟨Z1712,Z5229,Z1712,Z1712⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z4797 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1971,(R Z5663 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4038 u14 14) u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1310,(R (R Z4919 u15 15) u86 86),Z1310,Z1310⟩,⟨(R u57 Z2091 57),Z6122,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2952 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4234,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1498 u125 125),(R Z5071 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2290 u106 106),(R Z6677 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3384⟩,⟨⟨Z791,Z4652,Z791,Z791⟩,⟨Z1797,Z5301,Z1797,Z1797⟩,⟨(R u116 Z2599 116),(R (R Z7052 u64 64) u128 128),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3906,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1151,(R (R Z4845 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2007,Z5732,Z2007,Z2007⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7531,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z334,(R Z4105 u15 15),Z334,Z334⟩,⟨Z1336,(R Z4967 u15 15),Z1336,Z1336⟩,⟨Z2157,Z6298,Z2157,Z2157⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z7790 u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z561 4),Z4294,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z5128 u86 86) u106 106),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z6778 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3441⟩,⟨⟨Z879,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),Z879,Z879⟩,⟨(R u4 Z1836 4),Z5366,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2693 116),Z7120,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3985 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1181,Z1181⟩,⟨Z2041,(R Z5777 u106 106),Z2041,Z2041⟩,⟨(R Z2883 u64 64),(R (R Z7587 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4149 u86 86) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z5003 u15 15),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2217,Z6434,Z2217,Z2217⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4402,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5158 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2459,(R (R Z6862 u64 64) u128 128),Z2459,Z2459⟩,Z3538⟩,⟨⟨Z966,(R (R (R Z4754 u14 14) u78 78) u86 86),Z966,Z966⟩,⟨(R u117 Z1907 117),Z5404,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2714 116),Z7221,(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4781 u14 14) u78 78),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z7364,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4023 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),(R (R Z4898 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z5990,Z2071,Z2071⟩,⟨(R u121 Z2937 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,Z4190,Z436,Z436⟩,⟨(R Z1470 u61 61),(R Z5048 u15 15),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2264,(R (R Z6566 u64 64) u128 128),Z2264,Z2264⟩,Z3351⟩,⟨⟨(R Z754 u111 111),(R Z4573 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1735,Z5252,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1091,(R (R Z4817 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z311,(R (R Z4043 u14 14) u78 78),Z311,Z311⟩,⟨Z1315,(R (R Z4927 u15 15) u106 106),Z1315,Z1315⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6174,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2956 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4248,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1507,(R (R Z5078 u86 86) u106 106),Z1507,Z1507⟩,⟨(R u109 Z2328 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3412⟩,⟨⟨(R u96 Z803 96),Z4674,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1805,Z5328,Z1805,Z1805⟩,⟨Z2605,Z7085,Z2605,Z2605⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3938,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1158,(R (R Z4850 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z2024 u111 111),Z5747,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z7538 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4122 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,(R Z4972 u15 15),Z1340,Z1340⟩,⟨Z2161,Z6326,Z2161,Z2161⟩,⟨(R (R Z3075 u59 59) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1593,(R Z5134 u86 86),Z1593,Z1593⟩,⟨(R u109 Z2382 109),Z6797,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3469⟩,⟨⟨Z899,(R (R (R Z4739 u14 14) u15 15) u78 78),Z899,Z899⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5375 u106 106),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2698 116),Z7138,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3994 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R (R Z4871 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,(R Z5784 u106 106),Z2050,Z2050⟩,⟨(R u116 Z2898 116),Z7599,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4154 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1398 27),(R Z5010 u15 15),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,Z3204⟩,⟨⟨(R u109 Z640 109),(R Z4474 u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5174 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2467,(R (R Z6880 u64 64) u128 128),Z2467,Z2467⟩,Z3563⟩,⟨⟨Z970,(R (R (R Z4759 u14 14) u78 78) u86 86),Z970,Z970⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5522 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u116 Z2718 116),(R (R Z7237 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35223 ok35223)
