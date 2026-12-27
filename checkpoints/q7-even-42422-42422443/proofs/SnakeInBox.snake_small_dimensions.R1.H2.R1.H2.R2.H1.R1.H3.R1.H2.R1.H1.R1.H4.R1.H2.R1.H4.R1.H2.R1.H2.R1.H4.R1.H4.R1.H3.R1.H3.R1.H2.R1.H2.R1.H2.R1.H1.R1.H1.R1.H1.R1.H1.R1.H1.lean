import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18682 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 124805710987302) (lf 155659) (lf 155659)) (node (lf 6936804533563976614036) (lf 1153035864151556122) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1144037465621479638) (lf 3277077)) (node (node (lf 1204243) (lf 124805576359972) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 999917876343930928) (lf 16980091061) (lf 16980091061)) (lf 132506789404873) (lf 3539291)) (node (node (lf 120409073868939) (lf 140753059471464) (lf 120409073868939) (lf 120409073868939)) (lf 14564270277) (lf 9445818464107210014896) (lf 1523770)) (node (node (lf 3288670245) (lf 122060287361112) (lf 3288670245) (lf 3288670245)) (lf 981902380672499858) (lf 2072827) (lf 117660227125306))) (node (node (node (lf 1253521) (lf 1022413882368851988) (lf 1253521) (lf 1253521)) (node (lf 101717107859607) (lf 1153024869437767712) (lf 101717107859607) (lf 101717107859607)) (lf 123710025113761) (lf 3440943)) (node (node (lf 1220629) (lf 1022435874480783408) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1153035866164822072) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 3424615)) (node (node (lf 103364428988556) (lf 999913475881435148) (lf 103364428988556) (lf 103364428988556)) (lf 44535388872717) (lf 2056437) (lf 1966192)) (node (node (lf 1400875) (lf 7231916391796985692180) (lf 1400875) (lf 1400875)) (lf 122609976631495) (lf 9445872513900345131196) (lf 8486529206778466173004))) (node (node (node (lf 11476885643) (lf 124804636835862) (lf 11476885643) (lf 11476885643)) (node (lf 466997) (lf 140748226527264) (lf 466997) (lf 466997)) (lf 1859779) (lf 3408193)) (node (node (lf 1253401) (lf 140752723607612) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 122058945577028) (lf 125907840344261) (lf 125907840344261)) (lf 1941613) (lf 3408249)) (node (node (lf 2617548835) (lf 936833394418515994) (lf 2617548835) (lf 2617548835)) (lf 1062963875027648652) (lf 958517) (lf 138554572243056)) (node (node (lf 16107577512) (lf 6789140491931134230550) (lf 16107577512) (lf 16107577512)) (lf 123159866687688) (lf 140203773386943) (lf 138553498501216))) (node (node (node (lf 2214731789) (lf 1022424878290599968) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559963) (lf 855785096081768496) (lf 105016045559963) (lf 105016045559963)) (lf 57731273252903) (lf 3211601)) (node (node (lf 12416393365) (lf 1044959921408114758) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 999917878491414608) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 3441023)) (node (node (lf 1368103) (lf 122057603006512) (lf 1368103) (lf 1368103)) (lf 132506252353737) (lf 7986798647) (lf 131953475846196)) (node (node (lf 12550824083) (lf 1153040261929697302) (lf 12550824083) (lf 12550824083)) (lf 1126021967331868826) (lf 3514795) (lf 1022398488668962828)))) (node (node (node (node (lf 1161964990027153418) (lf 124807724253252) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 9002857884217955877012) (lf 999890387479085088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843297) (lf 3326231)) (node (node (lf 1812127763) (lf 1022418281623388198) (lf 1812127763) (lf 1812127763)) (node (lf 139650796044470) (lf 140749300269104) (lf 139650796044470) (lf 139650796044470)) (lf 1080992019110461640) (lf 3277149)) (node (node (lf 12684894363) (lf 140747018960908) (lf 12684894363) (lf 12684894363)) (lf 15638143177) (lf 9445818463007429755056) (lf 131953878499386)) (node (node (lf 7046832169) (lf 17181687950) (lf 7046832169) (lf 7046832169)) (lf 12618104419557713788998) (lf 2072701) (lf 131953878499386))) (node (node (node (lf 1646745) (lf 1022431474555158548) (lf 1646745) (lf 1646745)) (node (lf 100617327796375) (lf 122058542678048) (lf 100617327796375) (lf 100617327796375)) (lf 141302345441441) (lf 3424565)) (node (node (lf 151736094490645) (lf 140754334122032) (lf 151736094490645) (lf 151736094490645)) (node (lf 13624713411) (lf 140752388030520) (lf 13624713411) (lf 13624713411)) (lf 2056429) (lf 3457387)) (node (node (lf 19193397274) (lf 140746884349964) (lf 19193397274) (lf 19193397274)) (lf 114912724082885) (lf 2023651) (lf 123159664394326)) (node (node (lf 12550758563) (lf 7969822183543728963604) (lf 12550758563) (lf 12550758563)) (lf 135804653068439) (lf 2089087) (lf 125358687682646))) (node (node (node (lf 147335631970314) (lf 1022413882771505178) (lf 147335631970314) (lf 147335631970314)) (node (lf 101717107974297) (lf 855780697229885476) (lf 101717107974297) (lf 101717107974297)) (lf 107598678076773038304280644) (lf 3391811)) (node (node (lf 5972893719) (lf 15235530942) (lf 5972893719) (lf 5972893719)) (node (lf 125358017388738) (lf 122059750883408) (lf 125358017388738) (lf 125358017388738)) (lf 8389501029) (lf 3187075)) (node (node (lf 11476983971) (lf 140747824283674) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 16980549861) (lf 9297978767246163886132)) (node (node (lf 3691421747) (lf 1153018271696814102) (lf 3691421747) (lf 3691421747)) (lf 1008925627905540248) (lf 9445881521099197104318) (lf 131956831289446))) (node (node (node (lf 5436088337) (lf 124805307924512) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029082) (lf 999902483180912688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407277777063) (lf 3424599)) (node (node (lf 14564139161) (lf 124809469624400) (lf 14564139161) (lf 14564139161)) (node (lf 7047028807) (lf 140752388227152) (lf 7047028807) (lf 7047028807)) (lf 1657386792527724592) (lf 102266661453876)) (node (node (lf 127005875314855) (lf 140749837549624) (lf 127005875314855) (lf 127005875314855)) (lf 1080978823225868432) (lf 17114783927) (lf 9298140896832749518900)) (node (node (lf 33538930286613) (lf 1153012774407028762) (lf 33538930286613) (lf 33538930286613)) (lf 53332555817037) (lf 3211529) (lf 1022420478901846028)))) (node (node (node (node (lf 1335443) (lf 15234875484) (lf 1335443) (lf 1335443)) (node (lf 11437512781245968695334) (lf 999895885037305888) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 53332287299617) (lf 3195173)) (node (node (lf 12013707411) (lf 124805710577702) (lf 12013707411) (lf 12013707411)) (node (lf 4094107681) (lf 7674692312553558081592) (lf 4094107681) (lf 4094107681)) (lf 1080992019110232232) (lf 3408225)) (node (node (lf 10805747853) (lf 1153018271025725452) (lf 10805747853) (lf 10805747853)) (lf 13758980291) (lf 974947) (lf 117661435084876)) (node (node (lf 12416524455) (lf 855766402504769556) (lf 12416524455) (lf 12416524455)) (lf 119311441748167) (lf 14020088513050675347548) (lf 117661435084876))) (node (node (node (lf 1812045835) (lf 140752723279892) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925142) (lf 1153029267484344352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1153045214564909216) (lf 3359035)) (node (node (lf 1237015) (lf 1022435875017654328) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1153030368875036732) (lf 14161633475) (lf 14161633475)) (lf 1958091) (lf 3408241)) (node (node (lf 270361) (lf 882787999866716182) (lf 270361) (lf 270361)) (lf 114912724033677) (lf 2056403) (lf 139652339056726)) (node (node (lf 20267270182) (lf 1153030366190682132) (lf 20267270182) (lf 20267270182)) (lf 9076770979996205891734) (lf 25636626554) (lf 123159932829786))) (node (node (node (lf 13758472331) (lf 1022431474957811738) (lf 13758472331) (lf 13758472331)) (node (lf 101716906541208) (lf 7674692301558441803812) (lf 101716906541208) (lf 101716906541208)) (lf 134705812644037) (lf 3342661)) (node (node (lf 3825475609) (lf 124807723843652) (lf 3825475609) (lf 3825475609)) (node (lf 6912925767) (lf 14899724380) (lf 6912925767) (lf 6912925767)) (lf 16980517101) (lf 3416479)) (node (node (lf 10773348927599102173218) (lf 936836692953399328) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 7583965201) (lf 1040503) (lf 8043699249423435006004)) (node (node (lf 12282405043) (lf 1153022669743390742) (lf 12282405043) (lf 12282405043)) (lf 12765696388745191374874) (lf 141304358904033) (lf 9298194958719975735382))) (node (node (node (lf 11879456911) (lf 1022408385884373028) (lf 11879456911) (lf 11879456911)) (node (lf 1548349) (lf 122058542809136) (lf 1548349) (lf 1548349)) (lf 9076870067985174806694) (lf 3211609)) (node (node (lf 3959644171) (lf 124809469689944) (lf 3959644171) (lf 3959644171)) (node (lf 5973352521) (lf 17181687900) (lf 5973352521) (lf 5973352521)) (lf 132507057856721) (lf 123157382692916)) (node (node (lf 1035927981128999074) (lf 114361961136208) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1728595) (lf 7047159865) (lf 112162400469046)) (node (node (lf 93091568025198314593337364) (lf 999900282681229338) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1567305453124927564) (lf 3326217) (lf 124809469067276)))) (node (node (node (node (lf 204817) (lf 17181728910) (lf 204817) (lf 204817)) (node (lf 101717107957911) (lf 999900283083882528) (lf 101717107957911) (lf 101717107957911)) (lf 123710025179345) (lf 3309863)) (node (node (lf 14161207443) (lf 1022420481317765168) (lf 14161207443) (lf 14161207443)) (node (lf 175925887434784) (lf 972881985465417784) (lf 175925887434784) (lf 175925887434784)) (lf 893003) (lf 3391845)) (node (node (lf 846764701211852940) (lf 1153029266142167052) (lf 846764701211852940) (lf 846764701211852940)) (lf 14698504331) (lf 811059) (lf 1785946)) (node (node (lf 15637749925) (lf 999887088138846228) (lf 15637749925) (lf 15637749925)) (lf 122610110881943) (lf 114852565098911132447113276) (lf 126457528238156))) (node (node (node (lf 13624254603) (lf 1022418280549646358) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 1153035864554209312) (lf 3825655861) (lf 3825655861)) (lf 843875) (lf 3506491)) (node (node (lf 100065759912082) (lf 1022424880169648188) (lf 100065759912082) (lf 100065759912082)) (node (lf 11953940561512800755778) (lf 122058407903292) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 2056395) (lf 3506545)) (node (node (lf 15100813465) (lf 140747555848214) (lf 15100813465) (lf 15100813465)) (lf 936861435992506508) (lf 9224480056518695862450) (lf 131956428636256)) (node (node (lf 925745) (lf 855771900197208086) (lf 925745) (lf 925745)) (lf 6510288983) (lf 141304358887647) (lf 138553095848026))) (node (node (node (lf 9664848010) (lf 1022408385615937568) (lf 9664848010) (lf 9664848010)) (node (lf 11585104750433446215706) (lf 7969822193439333613606) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 9003074085041039229092) (lf 3457357)) (node (node (lf 10805780631) (lf 1022431477910601798) (lf 10805780631) (lf 10805780631)) (node (lf 126457260597442) (lf 1153035866970128452) (lf 126457260597442) (lf 126457260597442)) (lf 16980484301) (lf 3539325)) (node (node (lf 125355601207458) (lf 140748629590054) (lf 125355601207458) (lf 125355601207458)) (lf 132505178579145) (lf 8523800679) (lf 119858847760436)) (node (node (lf 12550856883) (lf 122058542596118) (lf 12550856883) (lf 12550856883)) (lf 122610245066907) (lf 141304291786976) (lf 8855464099248444571744))) (node (node (node (lf 14026940557) (lf 1022424878559035428) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 1153029268558086192) (lf 8389107765) (lf 8389107765)) (lf 7584161893) (lf 3359067)) (node (node (lf 12550627467) (lf 127558583386204) (lf 12550627467) (lf 12550627467)) (lf 14027399367) (lf 141303419314353) (lf 1490998)) (node (node (lf 2751782949) (lf 140750642856004) (lf 2751782949) (lf 2751782949)) (lf 14430134467) (lf 1024123) (lf 126456051843126)) (node (node (lf 103916265447573) (lf 104463940157466) (lf 103916265447573) (lf 103916265447573)) (lf 140202833862871) (lf 3293453) (lf 124804637245462))))) (node (node (node (node (node (lf 548875) (lf 124806382075952) (lf 548875) (lf 548875)) (node (lf 9002857885867424759972) (lf 140752387784730) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139653010940122) (lf 3326229)) (node (node (lf 1543675923) (lf 1044959919126413348) (lf 1543675923) (lf 1543675923)) (node (lf 138551150198964) (lf 1153040263674527792) (lf 138551150198964) (lf 138551150198964)) (lf 132506789404841) (lf 3178845)) (node (node (lf 981886983751221386) (lf 720654015100354572) (lf 981886983751221386) (lf 981886983751221386)) (lf 15638012101) (lf 8892402629997261095088) (lf 117660227125306)) (node (node (lf 3825541157) (lf 140751985033304) (lf 3825541157) (lf 3825541157)) (lf 1761367) (lf 2089211) (lf 119859250413626))) (node (node (node (lf 1384593) (lf 1022418280415428628) (lf 1384593) (lf 1384593)) (node (lf 135802102669463) (lf 936853186835775520) (lf 135802102669463) (lf 135802102669463)) (lf 141302345490593) (lf 3457327)) (node (node (lf 1243022086067363858) (lf 124806381666352) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 5570601027) (lf 1153040264211398712) (lf 5570601027) (lf 5570601027)) (lf 13355992207900459745322) (lf 3457383)) (node (node (lf 103364831641740) (lf 1153035863212032012) (lf 103364831641740) (lf 103364831641740)) (lf 51132727140365) (lf 2007267) (lf 2064508)) (node (node (lf 352291) (lf 1153018271562596372) (lf 352291) (lf 352291)) (lf 122609976631447) (lf 1153060609606975676) (lf 8855464088253328293964))) (node (node (node (lf 13624369291) (lf 124809469149206) (lf 13624369291) (lf 13624369291)) (node (lf 466985) (lf 1044957170078908448) (lf 466985) (lf 466985)) (lf 1859747) (lf 3440961)) (node (node (lf 1677910037) (lf 140754334220348) (lf 1677910037) (lf 1677910037)) (node (lf 112163609419970) (lf 140750643249220) (lf 112163609419970) (lf 112163609419970)) (lf 7584194661) (lf 3424633)) (node (node (lf 3422855203) (lf 84671925551130) (lf 3422855203) (lf 3422855203)) (lf 183623811153990) (lf 8389566565) (lf 139654083887216)) (node (node (lf 16107577488) (lf 6936714444521079078934) (lf 16107577488) (lf 16107577488)) (lf 1008925627905540248) (lf 9445881521099734106334) (lf 126459138850916))) (node (node (node (lf 3288473613) (lf 1022425977802244128) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 999900284157624368) (lf 105015911276699) (lf 105015911276699)) (lf 13208400238713586335814) (lf 3244369)) (node (node (lf 14563877013) (lf 140752723689542) (lf 14563877013) (lf 14563877013)) (node (lf 4899528773) (lf 1153040265822011472) (lf 4899528773) (lf 4899528773)) (lf 62129454063665) (lf 3473791)) (node (node (lf 6912663591) (lf 140749300678704) (lf 6912663591) (lf 6912663591)) (lf 132506252353681) (lf 7986667575) (lf 138550545711156)) (node (node (lf 6863008549520194945170) (lf 140752387751958) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1126021967331803290) (lf 3547567) (lf 1022399588180606988)))) (node (node (node (node (lf 1204363) (lf 124807858470982) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424645268) (lf 1153012774809681952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332555800657) (lf 3408159)) (node (node (lf 5570256915) (lf 1022424878693253158) (lf 5570256915) (lf 5570256915)) (node (lf 17047216314) (lf 140752387964976) (lf 17047216314) (lf 17047216314)) (lf 1080992019110461608) (lf 3342685)) (node (node (lf 10403094669) (lf 855766401967898636) (lf 10403094669) (lf 10403094669)) (lf 630859) (lf 974965) (lf 138550948364346)) (node (node (lf 7046897705) (lf 140753058775144) (lf 7046897705) (lf 7046897705)) (lf 12618104419557713788950) (lf 68727329366109) (lf 138550948364346))) (node (node (node (lf 1646761) (lf 1022435872601735188) (lf 1646761) (lf 1646761)) (node (lf 105015642742935) (lf 140750240350240) (lf 105015642742935) (lf 105015642742935)) (lf 141302345375905) (lf 3408183)) (node (node (lf 12147925139) (lf 1022420481854636088) (lf 12147925139) (lf 12147925139)) (node (lf 14161584323) (lf 122058542907452) (lf 14161584323) (lf 14161584323)) (lf 1941707) (lf 3539307)) (node (node (lf 19193397270) (lf 1153049057351761932) (lf 19193397270) (lf 19193397270)) (lf 114912724082829) (lf 2023635) (lf 126458199326806)) (node (node (lf 12550758539) (lf 7231970434992514236436) (lf 12550758539) (lf 12550758539)) (lf 9076798002144061571270) (lf 210015244730486) (lf 126458199326806))) (node (node (node (lf 1207006482650996746) (lf 1022418280818081818) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101717040857256) (lf 792723700545093668) (lf 101717040857256) (lf 101717040857256)) (lf 107598678076773038304280612) (lf 3195205)) (node (node (lf 2214797333) (lf 1022425980218163268) (lf 2214797333) (lf 2214797333)) (node (lf 125358017413317) (lf 118760007237720) (lf 125358017413317) (lf 125358017413317)) (lf 7315693645) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 792721504877281312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6510223437) (lf 16980549813) (lf 102266661453876)) (node (node (lf 3959857203) (lf 6936804516513626652694) (lf 3959857203) (lf 3959857203)) (lf 123159866572952) (lf 9408965512754617893054) (lf 138553901154406))) (node (node (node (lf 5436219409) (lf 124809469231136) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150619963546) (lf 1153024870511509552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266394310) (lf 3473751)) (node (node (lf 7969822190145161576596) (lf 1044959922079203408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436416069) (lf 122060286951512) (lf 5436416069) (lf 5436416069)) (lf 13577312604388730732592) (lf 112162266251316)) (node (node (lf 127005875298467) (lf 104466222268476) (lf 127005875298467) (lf 127005875298467)) (lf 1080987069898653840) (lf 16577781975) (lf 8855446060660679245876)) (node (node (lf 31339638464533) (lf 855780696558796826) (lf 31339638464533) (lf 31339638464533)) (lf 68725987057755) (lf 3227913) (lf 1022424876948422668)))) (node (node (node (node (lf 1597587) (lf 14899331171) (lf 1597587) (lf 1597587)) (node (lf 11437512781245968695318) (lf 1153018272367902752) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1585320401323098144) (lf 3227941)) (node (node (lf 14161191059) (lf 1044959919260631078) (lf 14161191059) (lf 14161191059)) (node (lf 4094042145) (lf 999902483717783608) (lf 4094042145) (lf 4094042145)) (lf 1080992018976014504) (lf 3490145)) (node (node (lf 12684894357) (lf 1153022669072302092) (lf 12684894357) (lf 12684894357)) (lf 14698520779) (lf 974931) (lf 123158993305676)) (node (node (lf 15637749927) (lf 7969669061156398088212) (lf 15637749927) (lf 15637749927)) (lf 119311441748119) (lf 14020088513050675347516) (lf 119860458373196))) (node (node (node (lf 9597722763) (lf 1022405086409916438) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 1153030366995988512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214564843680) (lf 3391803)) (node (node (lf 5838921751) (lf 124806918537272) (lf 5838921751) (lf 5838921751)) (node (lf 8338874188302428700867) (lf 1153035866433257532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958059) (lf 3441009)) (node (node (lf 6509830169) (lf 936831195395260438) (lf 6509830169) (lf 6509830169)) (lf 130306155323533) (lf 1859795) (lf 123159932829786)) (node (node (lf 20267221030) (lf 140747421220884) (lf 20267221030) (lf 20267221030)) (lf 9076798002144061472918) (lf 210015244730486) (lf 125358956118106))) (node (node (node (lf 13758505101) (lf 124804905271322) (lf 13758505101) (lf 13758505101)) (node (lf 1531963) (lf 1153024869706203172) (lf 1531963) (lf 1531963)) (lf 134705812644005) (lf 3162439)) (node (node (lf 5972959257) (lf 124809469526084) (lf 5972959257) (lf 5972959257)) (node (lf 12027736550504451858498) (lf 127558248546408) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175177933) (lf 3441021)) (node (node (lf 99517145063587) (lf 87970460434464) (lf 99517145063587) (lf 99517145063587)) (lf 62128917192781) (lf 974951) (lf 8265060178308352278580)) (node (node (lf 12550840499) (lf 855787293360226326) (lf 12550840499) (lf 12550840499)) (lf 12765696388745191309338) (lf 141304224686305) (lf 9298239994716249522262))) (node (node (node (lf 14026940559) (lf 1022413883442593828) (lf 14026940559) (lf 14026940559)) (node (lf 4094124085) (lf 1044939578966605872) (lf 4094124085) (lf 4094124085)) (lf 1908841) (lf 3227993)) (node (node (lf 6107389979) (lf 1044959922616074328) (lf 6107389979) (lf 6107389979)) (node (lf 7047094345) (lf 140753059430504) (lf 7047094345) (lf 7047094345)) (lf 141303419347153) (lf 131953475846196)) (node (node (lf 126456052383911) (lf 118760007647320) (lf 126456052383911) (lf 126456052383911)) (lf 6107619411) (lf 1693418338862825560) (lf 119858981978166)) (node (node (lf 101716973740197) (lf 1153024869035114522) (lf 101716973740197) (lf 101716973740197)) (lf 1567320846489067596) (lf 3195149) (lf 1044959917515800588)))) (node (node (node (node (lf 335889) (lf 1022399588717477908) (lf 335889) (lf 335889)) (node (lf 105015777091751) (lf 1153022670414479392) (lf 105015777091751) (lf 105015777091751)) (lf 141302345490649) (lf 3326247)) (node (node (lf 12013756563) (lf 1022424879364341808) (lf 12013756563) (lf 12013756563)) (node (lf 175925887369248) (lf 122058542874680) (lf 175925887369248) (lf 175925887369248)) (lf 892971) (lf 3424613)) (node (node (lf 87971266199692) (lf 7674737324360576057356) (lf 87971266199692) (lf 87971266199692)) (lf 981896882577490058) (lf 679987) (lf 1835104)) (node (node (lf 12416589993) (lf 6789140490831622602772) (lf 12416589993) (lf 12416589993)) (lf 135804250415303) (lf 141304224719037) (lf 131955086458956))) (node (node (node (lf 10403045515) (lf 1022420479572934678) (lf 10403045515) (lf 10403045515)) (node (lf 466999) (lf 999917875270189088) (lf 466999) (lf 466999)) (lf 811075) (lf 3522875)) (node (node (lf 117657945956498) (lf 1022435875286089788) (lf 117657945956498) (lf 117657945956498)) (node (lf 1459221259681833026) (lf 140750105575484) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 2056363) (lf 3359091)) (node (node (lf 15100813457) (lf 792718206342397978) (lf 15100813457) (lf 15100813457)) (lf 8707800064226900869260) (lf 2007157) (lf 138553498501216)) (node (node (lf 7583703081) (lf 7969714098252183502870) (lf 7583703081) (lf 7583703081)) (lf 6510288921) (lf 141304358887615) (lf 125359358771296))) (node (node (node (lf 1179791) (lf 1022413883174158368) (lf 1179791) (lf 1179791)) (node (lf 94905178115550791936065562) (lf 1153022670817132582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9003056068993060733092) (lf 3359055)) (node (node (lf 12416393367) (lf 1022435875957178438) (lf 12416393367) (lf 12416393367)) (node (lf 1035945575462789314) (lf 122058944774212) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175194343) (lf 3359103)) (node (node (lf 1026919682362613922) (lf 104465416962096) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 132506252353741) (lf 8523800663) (lf 123157382692916)) (node (node (lf 12282388643) (lf 140750240268310) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 141304157569248) (lf 8855473106447699329120))) (node (node (node (lf 11879587985) (lf 1022425978070679588) (lf 11879587985) (lf 11879587985)) (node (lf 12685107381) (lf 1153030368069730352) (lf 12685107381) (lf 12685107381)) (lf 62129454227497) (lf 3391835)) (node (node (lf 14698111115) (lf 17181728860) (lf 14698111115) (lf 14698111115)) (lf 14564270279) (lf 132506789224625) (lf 117659958689846)) (node (node (lf 3288670247) (lf 122059079401542) (lf 3288670247) (lf 3288670247)) (lf 14430134419) (lf 1040507) (lf 138550679928886)) (node (node (lf 101716973625493) (lf 122058542628890) (lf 101716973625493) (lf 101716973625493)) (lf 140202699612375) (lf 3326221) (lf 124804905680922))))) (node (node (node (node (node (lf 286739) (lf 124806918946872) (lf 286739) (lf 286739)) (node (lf 9002857885867424759956) (lf 1153049058291286042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 139653010940118) (lf 3162391)) (node (node (lf 1812111379) (lf 140752723410980) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866551) (lf 122057602596912) (lf 140200551866551) (lf 140200551866551)) (lf 132506789388489) (lf 3195229)) (node (node (lf 10805797013) (lf 792711609138413580) (lf 10805797013) (lf 10805797013)) (lf 14564335817) (lf 9445818464107209818288) (lf 119859250413626)) (node (node (lf 7046766629) (lf 14899331164) (lf 7046766629) (lf 7046766629)) (lf 48934106587159) (lf 2056411) (lf 123157785346106))) (node (node (node (lf 1646737) (lf 1022420479438716948) (lf 1646737) (lf 1646737)) (node (lf 105015642841255) (lf 972881983854805024) (lf 105015642841255) (lf 105015642841255)) (lf 141302345441489) (lf 3522863)) (node (node (lf 151734215417874) (lf 1044959919931719728) (lf 151734215417874) (lf 151734215417874)) (node (lf 97322144410151951708749891) (lf 122058139467832) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1958125) (lf 3506535)) (node (node (lf 2214813719) (lf 1153040261258608652) (lf 2214813719) (lf 2214813719)) (lf 51132458639373) (lf 2007251) (lf 2080894)) (node (node (lf 483371) (lf 7231952420594004721684) (lf 483371) (lf 483371)) (lf 135804653068487) (lf 1153060609606910140) (lf 8855473095452583051340))) (node (node (node (lf 7453250302387237781643) (lf 1044959918186889238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 466969) (lf 140752387833888) (lf 466969) (lf 466969)) (lf 1876069) (lf 3522881)) (node (node (lf 2214797335) (lf 124807724646468) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878649893058) (lf 972891881472720976) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8389533805) (lf 3449251)) (node (node (lf 11208532131) (lf 122056126611482) (lf 11208532131) (lf 11208532131)) (lf 22415016010) (lf 8389566517) (lf 100067638165556)) (node (node (lf 131953274978448) (lf 1153012774138593302) (lf 131953274978448) (lf 131953274978448)) (lf 123159866687640) (lf 9445881521099734106302) (lf 131956697071716))) (node (node (node (lf 5435957261) (lf 1022431475360464928) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 1153022671488221232) (lf 105015911211163) (lf 105015911211163)) (lf 13208400238713586335782) (lf 3260753)) (node (node (lf 12416458905) (lf 1022435876628267088) (lf 12416458905) (lf 12416458905)) (node (lf 5436416071) (lf 122059750080592) (lf 5436416071) (lf 5436416071)) (lf 1657386792527921232) (lf 3506559)) (node (node (lf 10847144912192706764834) (lf 104465953833016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1080987069898653896) (lf 17114783975) (lf 9298122882434240004148)) (node (node (lf 1482805) (lf 1153049058022850582) (lf 1482805) (lf 1482805)) (lf 1126020317460381850) (lf 3383707) (lf 1022405085738827788)))) (node (node (node (node (lf 1335435) (lf 124808529559632) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 6789194540624220913696) (lf 1499191) (lf 1499191)) (lf 53332555800609) (lf 3490079)) (node (node (lf 10134659219) (lf 1022431475763118118) (lf 10134659219) (lf 10134659219)) (node (lf 17047216310) (lf 1153049059767681072) (lf 17047216310) (lf 17047216310)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 12684845205) (lf 999887087601975308) (lf 12684845205) (lf 12684845205)) (lf 6107537483) (lf 958547) (lf 139650460008506)) (node (node (lf 11342766245) (lf 5903633724897170210836) (lf 11342766245) (lf 11342766245)) (lf 12618104419007622332438) (lf 68727329235005) (lf 9298122885732774887482))) (node (node (node (lf 109962438312080) (lf 124804502618132) (lf 109962438312080) (lf 109962438312080)) (node (lf 135801968320663) (lf 7674728328156437577760) (lf 135801968320663) (lf 135801968320663)) (lf 1153045214564909264) (lf 3424567)) (node (node (lf 12147957909) (lf 1022424879901212728) (lf 12147957909) (lf 12147957909)) (node (lf 13624729795) (lf 140750240579644) (lf 13624729795) (lf 13624729795)) (lf 1941675) (lf 3285391)) (node (node (lf 19193348118) (lf 104463537913876) (lf 19193348118) (lf 19193348118)) (lf 112713566560397) (lf 2023603) (lf 131955757547606)) (node (node (lf 102266058326154) (lf 7674692292762348781588) (lf 102266058326154) (lf 102266058326154)) (lf 8191327264458147414166) (lf 210015244730486) (lf 131955757547606))) (node (node (node (lf 147339658502154) (lf 1022420479841370138) (lf 147339658502154) (lf 147339658502154)) (node (lf 101717040857240) (lf 1153018272636338212) (lf 101717040857240) (lf 101717040857240)) (lf 107598678076771388835266596) (lf 3227973)) (node (node (lf 3825410069) (lf 1022431477776384068) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 122060287754328) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 3375485)) (node (node (lf 1351717) (lf 104464343220256) (lf 1351717) (lf 1351717)) (lf 7583965261) (lf 16443547829) (lf 8412553066105004310580)) (node (node (lf 3959873587) (lf 855785094336938006) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 141304359002353) (lf 138554572243056))) (node (node (node (lf 9731956877) (lf 1044959918857977888) (lf 9731956877) (lf 9731956877)) (node (lf 9224218816401005428890) (lf 936853187909517360) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076870068535266394278) (lf 3490135)) (node (node (lf 1269787) (lf 140752723771472) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 140751984623704) (lf 5973286981) (lf 5973286981)) (lf 141303419363537) (lf 1474612)) (node (node (lf 100066833784994) (lf 122058408312892) (lf 100066833784994) (lf 100066833784994)) (lf 1080987069898621072) (lf 16577781943) (lf 9298185932829023305780)) (node (node (lf 33538661720085) (lf 1153018271965249562) (lf 33538661720085) (lf 33538661720085)) (lf 68725718605901) (lf 3260681) (lf 1022431474018287628)))) (node (node (node (node (lf 1597603) (lf 15235530894) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 855785095008026656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1585320401323032608) (lf 3260709)) (node (node (lf 10403111059) (lf 140752723427366) (lf 10403111059) (lf 10403111059)) (node (lf 3825606689) (lf 1153024871048380472) (lf 3825606689) (lf 3825606689)) (lf 893027) (lf 3514795)) (node (node (lf 12684894349) (lf 1153024868095590412) (lf 12684894349) (lf 12684894349)) (lf 13758980235) (lf 974899) (lf 131955086458956)) (node (node (lf 11879653541) (lf 6789122476433113088020) (lf 11879653541) (lf 11879653541)) (lf 122610110881991) (lf 14020088513050675216444) (lf 123158993305676))) (node (node (node (lf 10403029131) (lf 1022407285433204758) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 7969930276531855818784) (lf 1515577) (lf 1515577)) (lf 1153045214162190496) (lf 3440955)) (node (node (lf 10256777044238889312274) (lf 1044959920468590648) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1613893) (lf 999917877149237308) (lf 1613893) (lf 1613893)) (lf 1859787) (lf 3457393)) (node (node (lf 270353) (lf 82472902295574) (lf 270353) (lf 270353)) (lf 130305886822541) (lf 1859763) (lf 131956025983066)) (node (node (lf 1450033) (lf 855768601662275606) (lf 1450033) (lf 1450033)) (lf 9076798001593970114710) (lf 141304358953183) (lf 126458467762266))) (node (node (node (lf 112159850864778) (lf 1044959918455324698) (lf 112159850864778) (lf 112159850864778)) (node (lf 11585104750433446281258) (lf 122058542710820) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 128108474179749) (lf 3293511)) (node (node (lf 5973155865) (lf 1044959921273897028) (lf 5973155865) (lf 5973155865)) (node (lf 127008023060679) (lf 17181687998) (lf 127008023060679) (lf 127008023060679)) (lf 16980484325) (lf 3473789)) (node (node (lf 125906229436579) (lf 122056529264672) (lf 125906229436579) (lf 125906229436579)) (lf 62127843418129) (lf 974935) (lf 9298077846437966217268)) (node (node (lf 12148170915) (lf 1153024868766679062) (lf 12148170915) (lf 12148170915)) (lf 104576584816600607743361050) (lf 141304291885296) (lf 9298239996915272777818))) (node (node (node (lf 10805715085) (lf 1022418281489170468) (lf 10805715085) (lf 10805715085)) (node (lf 8389107771) (lf 140750240481328) (lf 8389107771) (lf 8389107771)) (lf 7047274597) (lf 3277145)) (node (node (lf 12550627475) (lf 140752723837016) (lf 12550627475) (lf 12550627475)) (lf 7047159881) (lf 132507057660081) (lf 138550545711156)) (node (node (lf 126456052375714) (lf 14899724430) (lf 126456052375714) (lf 126456052375714)) (lf 6107586579) (lf 1693418338862825528) (lf 123157516910646)) (node (node (lf 101716973740181) (lf 936853186433122330) (lf 101716973740181) (lf 101716973740181)) (lf 123710025195735) (lf 3244301) (lf 140752723214348)))) (node (node (node (node (lf 598033) (lf 1022405086275698708) (lf 598033) (lf 598033)) (node (lf 105015777091735) (lf 855787294031314976) (lf 105015777091735) (lf 105015777091735)) (lf 123710025179297) (lf 3359023)) (node (node (lf 14161240211) (lf 1022425978875985968) (lf 14161240211) (lf 14161240211)) (node (lf 175925618933792) (lf 140750240546872) (lf 175925618933792) (lf 175925618933792)) (lf 811083) (lf 3457381)) (node (node (lf 103364831690900) (lf 7969885229540465754124) (lf 103364831690900) (lf 103364831690900)) (lf 1679437) (lf 111830139851395718072385586) (lf 1867876)) (node (node (lf 15637815465) (lf 7674584206371291693076) (lf 15637815465) (lf 15637815465)) (lf 119311441649815) (lf 141304224653501) (lf 138552156323916))) (node (node (node (lf 11476787339) (lf 1022424877619511318) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 1153040262600785952) (lf 3825655833) (lf 3825655833)) (lf 1876195) (lf 3350935)) (node (node (lf 117659959230615) (lf 124807186972732) (lf 117659959230615) (lf 117659959230615)) (node (lf 1459221259950293061) (lf 140752388063292) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1663147) (lf 3424627)) (node (node (lf 123156108083344) (lf 104463940567066) (lf 123156108083344) (lf 123156108083344)) (lf 1062963875027697804) (lf 1024117) (lf 131956697071716)) (node (node (lf 7583703057) (lf 999887088273063958) (lf 7583703057) (lf 7583703057)) (lf 12691792317210438467608) (lf 141304358756543) (lf 126458870415456))) (node (node (node (lf 1171594) (lf 1022418281220735008) (lf 1171594) (lf 1171594)) (node (lf 11585104749883086422042) (lf 1153024869840420902) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003074083391570215076) (lf 3457359)) (node (node (lf 14563877015) (lf 124807858061382) (lf 14563877015) (lf 14563877015)) (node (lf 126458200129735) (lf 140750642446404) (lf 126458200129735) (lf 126458200129735)) (lf 17114734831) (lf 3383707)) (node (node (lf 125356406513826) (lf 936845489046421552) (lf 125356406513826) (lf 125356406513826)) (lf 123709085556881) (lf 8523800631) (lf 125356405981236)) (node (node (lf 12282388627) (lf 999913476552523798) (lf 12282388627) (lf 12282388627)) (lf 120410684874907) (lf 3162371) (lf 9298194966416557129828))) (node (node (node (lf 14027071633) (lf 1022431475628900388) (lf 14027071633) (lf 14027071633)) (node (lf 139100906021045) (lf 999913478297354288) (lf 139100906021045) (lf 139100906021045)) (lf 7047258153) (lf 3440987)) (node (node (lf 14698373275) (lf 127558584352872) (lf 14698373275) (lf 14698373275)) (lf 15638012103) (lf 141303419117745) (lf 131953610063926)) (node (node (lf 3825541159) (lf 122059750490192) (lf 3825541159) (lf 3825541159)) (lf 14698569923) (lf 1007707) (lf 8486529194683838267446)) (node (node (lf 134702591025317) (lf 140750240301082) (lf 134702591025317) (lf 134702591025317)) (lf 1144037465621479638) (lf 3178773) (lf 124805308334112))))) (node (node (node (node (node (lf 548883) (lf 124807187382332) (lf 548883) (lf 548883)) (node (lf 9002839869819446395028) (lf 855775199403229216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139652943790294) (lf 3211543)) (node (node (lf 5570207763) (lf 1022413883576811558) (lf 5570207763) (lf 5570207763)) (node (lf 12819316918) (lf 1044931877553274928) (lf 12819316918) (lf 12819316918)) (lf 132506789388457) (lf 3244381)) (node (node (lf 10805797005) (lf 936826797214531596) (lf 10805797005) (lf 10805797005)) (lf 15638077641) (lf 9445818464106941382832) (lf 123157785346106)) (node (node (lf 3825606697) (lf 17181032540) (lf 3825606697) (lf 3825606697)) (lf 48934106488855) (lf 2056379) (lf 125356808634426))) (node (node (node (lf 1384601) (lf 1022424877485293588) (lf 1384601) (lf 1384601)) (node (lf 105015642841239) (lf 104464342810656) (lf 105015642841239) (lf 105015642841239)) (lf 123709622460577) (lf 3375413)) (node (node (lf 151736094466066) (lf 140752723509296) (lf 151736094466066) (lf 151736094466066)) (node (lf 13356277955) (lf 140749837140024) (lf 13356277955) (lf 13356277955)) (lf 1941731) (lf 3359083)) (node (node (lf 157232310468630) (lf 122055186677772) (lf 157232310468630) (lf 157232310468630)) (lf 100344827939109294114947084) (lf 2007219) (lf 119861129461846)) (node (node (lf 3959775267) (lf 7674674278363839266836) (lf 3959775267) (lf 3959775267)) (lf 122609976533143) (lf 1139548161054703804) (lf 119861129461846))) (node (node (node (lf 1155085) (lf 1022405086678351898) (lf 1155085) (lf 1155085)) (node (lf 101717107974313) (lf 1153049058693939232) (lf 101717107974313) (lf 101717107974313)) (lf 57731139018789) (lf 3547567)) (node (node (lf 3825410071) (lf 124809066823768) (lf 3825410071) (lf 3825410071)) (node (lf 125357748953282) (lf 114361960726608) (lf 125357748953282) (lf 125357748953282)) (lf 7584194637) (lf 3506553)) (node (node (lf 12013838499) (lf 1044919785475604506) (lf 12013838499) (lf 12013838499)) (lf 22414966854) (lf 7852564533) (lf 7896026217641687826484)) (node (node (lf 131953274978448) (lf 855780696290361366) (lf 131953274978448) (lf 131953274978448)) (lf 119311374549144) (lf 9445881521099733975230) (lf 138553766936676))) (node (node (node (lf 3288604689) (lf 1022435873407041568) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029098) (lf 855787295105056816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13208400238163494748198) (lf 3342673)) (node (node (lf 14563942553) (lf 124808529150032) (lf 14563942553) (lf 14563942553)) (node (lf 5973286983) (lf 140751447752784) (lf 5973286983) (lf 5973286983)) (lf 1657386792527921200) (lf 3539327)) (node (node (lf 127004935774371) (lf 122058139877432) (lf 127004935774371) (lf 127004935774371)) (lf 1008921229187940496) (lf 17114783959) (lf 8265123228703135580212)) (node (node (lf 33538930286629) (lf 855771900465643546) (lf 33538930286629) (lf 33538930286629)) (lf 9224371956382669815962) (lf 3178761) (lf 1022413881831981068)))) (node (node (node (node (lf 1597579) (lf 124809066430552) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 855780696961450016) (lf 31339772698647) (lf 31339772698647)) (lf 53332555735073) (lf 3522847)) (node (node (lf 10403094675) (lf 1022435873809694758) (lf 10403094675) (lf 10403094675)) (node (lf 4094107697) (lf 855787295641927736) (lf 4094107697) (lf 4094107697)) (lf 1049465172316979368) (lf 3375457)) (node (node (lf 12684845197) (lf 1153009474932572172) (lf 12684845197) (lf 12684845197)) (lf 745547) (lf 958515) (lf 1671244)) (node (node (lf 11879653543) (lf 6789077440436839301140) (lf 11879653543) (lf 11879653543)) (lf 122610110882003) (lf 68726792364093) (lf 9298140900131284402234))) (node (node (node (lf 1138699) (lf 1044959918052671508) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 7969876233336327274528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1013431976446263456) (lf 3473719)) (node (node (lf 98966248267922) (lf 1022431476971077688) (lf 98966248267922) (lf 98966248267922)) (node (lf 14161600707) (lf 1153029269363392572) (lf 14161600707) (lf 14161600707)) (lf 1958115) (lf 3375473)) (node (node (lf 1318945) (lf 104463672131606) (lf 1318945) (lf 1318945)) (lf 130306155323589) (lf 2056419) (lf 138552827412566)) (node (node (lf 20267270186) (lf 1153024868632461332) (lf 20267270186) (lf 20267270186)) (lf 9076798002144061571222) (lf 210015244730486) (lf 138552827412566))) (node (node (node (lf 147339658526733) (lf 1022424877887946778) (lf 147339658526733) (lf 147339658526733)) (node (lf 101717040758936) (lf 7674674287159932289060) (lf 101717040758936) (lf 101717040758936)) (lf 130307766132901) (lf 3260741)) (node (node (lf 5972893717) (lf 1022435875822960708) (lf 5972893717) (lf 5972893717)) (node (lf 5839052867) (lf 140751985426520) (lf 5839052867) (lf 5839052867)) (lf 16175177957) (lf 3391869)) (node (node (lf 1315079681179164706) (lf 882793497424855072) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 7584096337) (lf 2023543) (lf 112162266251316)) (node (node (lf 3959840803) (lf 999900282412793878) (lf 3959840803) (lf 3959840803)) (lf 12765696388745191374922) (lf 141304359002337) (lf 8486529212276024311894))) (node (node (node (lf 10805715087) (lf 140752723378208) (lf 10805715087) (lf 10805715087)) (node (lf 9224227823600260169882) (lf 972881984928546864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076843046387410583718) (lf 3178841)) (node (node (lf 3959644179) (lf 124809066020952) (lf 3959644179) (lf 3959644179)) (node (lf 7047028805) (lf 140752388292696) (lf 7047028805) (lf 7047028805)) (lf 132507191877809) (lf 117659824472116)) (node (node (lf 126455112851618) (lf 140750105985084) (lf 126455112851618) (lf 126455112851618)) (lf 8855446076609772716176) (lf 16577650871) (lf 9298239976024551850036)) (node (node (lf 93091568025198314593337380) (lf 855785094605373466) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725987057741) (lf 3293449) (lf 124803965747212)))) (node (node (node (node (lf 106663500726410) (lf 127558583697512) (lf 106663500726410) (lf 106663500726410)) (node (lf 105015777091763) (lf 7969822190140798730272) (lf 105015777091763) (lf 105015777091763)) (lf 1585320401054597152) (lf 3309861)) (node (node (lf 12013723795) (lf 1022418282294476848) (lf 12013723795) (lf 12013723795)) (node (lf 175925887434800) (lf 936853188446388280) (lf 175925887434800) (lf 175925887434800)) (lf 1007725) (lf 3375461)) (node (node (lf 12684796045) (lf 999906878811570188) (lf 12684796045) (lf 12684796045)) (lf 14698504387) (lf 811091) (lf 1753174)) (node (node (lf 12416524453) (lf 7969714097152671875092) (lf 12416524453) (lf 12416524453)) (lf 135804653084887) (lf 14020088513050138345532) (lf 125358016593996))) (node (node (node (lf 11476770955) (lf 1022413882503069718) (lf 11476770955) (lf 11476770955)) (node (lf 3825655861) (lf 999913477223612448) (lf 3825655861) (lf 3825655861)) (lf 827491) (lf 3473723)) (node (node (lf 118209782161559) (lf 140752723574840) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459208065542299714) (lf 1153040264479834172) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1859755) (lf 3482023)) (node (node (lf 794657) (lf 122055858176022) (lf 794657) (lf 794657)) (lf 1062963875027697860) (lf 1728691) (lf 139652607492186)) (node (node (lf 401449) (lf 6789122477532624715798) (lf 401449) (lf 401449)) (lf 1777753) (lf 141304358953151) (lf 131956025983066))) (node (node (node (lf 9664848010) (lf 1022407286104293408) (lf 9664848010) (lf 9664848010)) (node (lf 11585104750433446281242) (lf 1153018272770555942) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 9003074085041039229124) (lf 3342663)) (node (node (lf 10268893333) (lf 140752723673156) (lf 10268893333) (lf 10268893333)) (node (lf 117661167575234) (lf 999913479639531588) (lf 117661167575234) (lf 117661167575234)) (lf 15906676941) (lf 3506557)) (node (node (lf 98967322140834) (lf 140748226936864) (lf 98967322140834) (lf 98967322140834)) (lf 101553901350691461164236816) (lf 974903) (lf 117659824472116)) (node (node (lf 12148170899) (lf 104463671722006) (lf 12148170899) (lf 12148170899)) (lf 12765696388194831515674) (lf 141304291885280) (lf 8486529217773582450784))) (node (node (node (lf 11879456909) (lf 1022420480512458788) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860085) (lf 882802290162434096) (lf 68723570860085) (lf 68723570860085)) (lf 7584161895) (lf 3342681)) (node (node (lf 14698111123) (lf 15235530844) (lf 14698111123) (lf 14698111123)) (lf 13490512069) (lf 141303419314385) (lf 139650057355316)) (node (node (lf 1384489) (lf 17181425806) (lf 1384489) (lf 1384489)) (lf 14698602707) (lf 1693418338862694456) (lf 125356540198966)) (node (node (lf 103915996995749) (lf 972881983452151834) (lf 103915996995749) (lf 103915996995749)) (lf 140202833862875) (lf 3260685) (lf 124804503027732)))) (node (node (node (node (lf 1188989886728962064) (lf 1022407285298987028) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 135802505339063) (lf 999902482107170848) (lf 135802505339063) (lf 135802505339063)) (lf 141302345490641) (lf 3408175)) (node (node (lf 7748434236364146507923) (lf 1022431476434206768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 999913478834225208) (lf 1597507) (lf 1597507)) (lf 811051) (lf 3359079)) (node (node (lf 103364831690892) (lf 7969930265536739541004) (lf 103364831690892) (lf 103364831690892)) (lf 51132727140421) (lf 2023669) (lf 1884262)) (node (node (lf 15637881001) (lf 855780696156143636) (lf 15637881001) (lf 15637881001)) (lf 135804250415255) (lf 1153060609606975724) (lf 8486466156383682871372))) (node (node (node (lf 13624270987) (lf 1022431474689376278) (lf 13624270987) (lf 13624270987)) (node (lf 3825639465) (lf 122056528855072) (lf 3825639465) (lf 3825639465)) (lf 1892579) (lf 3375425)) (node (node (lf 117659959222418) (lf 1044959920737026108) (lf 117659959222418) (lf 117659959222418)) (node (lf 125907840311491) (lf 1153049060572987452) (lf 125907840311491) (lf 125907840311491)) (lf 9224444023323630321834) (lf 3252619)) (node (node (lf 1335331) (lf 882790198889971738) (lf 1335331) (lf 1335331)) (lf 1062962225558880396) (lf 958565) (lf 131956831289446)) (node (node (lf 11879645328) (lf 1153009475603660822) (lf 11879645328) (lf 11879645328)) (lf 123709622509721) (lf 140204310257855) (lf 131956428636256))) (node (node (node (lf 1187857) (lf 1022420480244023328) (lf 1187857) (lf 1187857)) (node (lf 105016045559979) (lf 140748629180454) (lf 105016045559979) (lf 105016045559979)) (lf 1892455) (lf 3490127)) (node (node (lf 10805780629) (lf 124809469542470) (lf 10805780629) (lf 10805780629)) (node (lf 126458200121538) (lf 140750776664134) (lf 126458200121538) (lf 126458200121538)) (lf 17114718439) (lf 3408255)) (node (node (lf 125356406538405) (lf 96766553456688) (lf 125356406538405) (lf 125356406538405)) (lf 132505178579089) (lf 7986798679) (lf 126455917625396)) (node (node (lf 12550824099) (lf 1153035863883120662) (lf 12550824099) (lf 12550824099)) (lf 1126021967331868874) (lf 3416479) (lf 124804100358156))) (node (node (node (lf 14027202705) (lf 1022435873675477028) (lf 14027202705) (lf 14027202705)) (node (lf 16980091067) (lf 1153035865627951152) (lf 16980091067) (lf 16980091067)) (lf 132506789404901) (lf 3490139)) (node (node (lf 120409073868947) (lf 17181728990) (lf 120409073868947) (lf 120409073868947)) (lf 14027399365) (lf 9445818464107210014928) (lf 112162668904506)) (node (node (lf 7046766631) (lf 140751448162384) (lf 7046766631) (lf 7046766631)) (lf 14698569875) (lf 1007675) (lf 112162668904506)) (node (node (lf 134702591025301) (lf 999913476820959258) (lf 134702591025301) (lf 134702591025301)) (lf 123160269373654) (lf 3195157) (lf 124805576769572))))))
set_option maxRecDepth 524288 in
private def p18682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c5bf4b7d8b062df25f8c18d02d92dd621e8b7496c316045b04b438b0a2d0a5a0c58716812cee0c68b3a835b01040d645c78b06171a2e2c5830b8917262c185c88b87160c2e145cb8b06172a57ac58315e90f8e2c283e287c316141f0426f8b0e09ba1f3c58507cd0f7e2c283de87cb16141f245a38b02168a0a5c44302950ace22082b288e310fc2384459887a116222dc43d08b511be21f846e88db10fc236446b887e11aa133c58704cd09a62c3826884d7161c135426d8b0e09b222ec43d08b9169e2c085a68b4b16042d245a18b0216822cfc5810b3d2e462c28b9097df04dc51545dd8772260a004c5dd0011015e02b803d007e12fa3a0c1b90e812fb616d8441055e14e25f5c4b7035606a429c8be986f20dec00b4be794422a5414a8a6a97cb0ac418d800b07012f8e091811d17c300d402a4bdf80e600fc02c4bdd86160d2c1a24b95852a291234bcafd0d2d158621c856117b91b3e5ca86ce97bb058c2324bdb8a8613242c9c5790b252f6631686d295ff2bfc14c45958af21652583c1a5160d2f5e26d850097ab0a145e4465d8d6e19725e9c13705312dee2bc8b7b0b250e461c8853897a312cc2824bcf8c4618da30ec6dd0c392f360bc889297772eec00f4bcb803e2eec0274bc989ba17125e3c4db08d92f16590863e845f0764117469d8d6e1a725e1c5830b0e0a2a2f5c6bf0bd6007a5d8c01f1762053a5e0c543099210dc1038205029a09c42258593177f1a6c36286d28c0b1b2430245ed8bda007a5dec6710bff1b2c2ff4bbb8be617a25dcc3eb07da1e523e0c7b90f820fa43ce46bd86c600b2316c6c50c59147636286bd0a3919ce35f86728be71b2c2f94bb781ce01ec0164bb580fa00b23a6c27904ea1d325d9c3eb0f652ec630885e88bdb17b405286ad0c012d3e00f8b4f0ce92ebe00f83570bd61afc33146138d7e184a5d6caff052d2eae074802c9753031c06a838a8c77096431d83d6974f0ddc15782d6974b01f409e802906d907860f081df16d518ee31d86470d012c962c1856509be171258fc57f164919e658f8678842b158c10a41a7834e053a5c0c07b02792d765c085c48cd31b1433446a7894613945ae86a68cbf1a5432f4ba380fe00b2351c6470c7516b635b86a28a2b15ec2d6851504a92e8659086cc96b715fc5ad4b9f86e60f3a5cec57f01e60f4a5cdc02b038d2e6613f85870b492e5e5b284be972b1b443484b938d9a196e36e865a972312d429983e4842b02cc10a4b8f85a2118a5c6c07100b12e2e2458b89833609425c3c30300592bee2c38af904da2bec0ef8b6d83c22db25c2cb4f003d2be62c384bd035206ac57c4b8386e60e2a5c0c52d04cd1aa635484a296ff13742e149eb93d6168a5bec5670b8516be2bc855b0b5d2d562c383e10a6e09ba2efc5df0d9d1b6e1a684e88d2715f418684cd16a919ee36e86788bcb04dc20a45e189ba17221e8c0b313b10f062bc86db0dbe17942ef86cd0cf60f021e2c5e10d250f061e983d1093214342c843b3812a02fa0e1c3c100520f120e0c1c3004607021d6c3b30a560eb25bdc62516f315ec2ac85ac88cf10e42334b778b9a17125bac193031a11625b9c43f088605ba5b8c5e50d4e128a33fc5e10cfd2c5636685e50cf21b6c58a450b861e15ec285850d0b560dac1e74b6f8da219ea5b6c319062e005a5b5c3150622005a1b5c36b0cf52da602182b1013a005a5b3c6a10dc12d962208443002d2d8e2ad85aa8cb31b5435b865896c313642d24b5f95fa1aba5aec6dd0d5d2d5636f85df0cf61b6c2f286cd07da164428683ce8c4b2d5436d45e38bc61892350c6c50d412d6e0e6825496b3037405c49eb8a4a0f7a2d5c57b0b55271e50789c7024a27aa5abc67916ab1b7436645b38af616cc5aa81b08c471adc3114b558c461adc3714b5380ba016c005802101752d4604680ae969f1ab42f64b4d83ba14e404c823096970a9c16c4b4988d205ba105c18d028a056a100c2010a4e082a5a3c18f02d92d1610f824e96870ddc1f040918126024429c4b4183a6099a59fc0b90ade02ea1cbc1d104610e3e1c783970a712cf6070802c967705140ac4b398332123a156c2ad05ad06b6132814903592cde17b82f9066d2cd618984be87430e941d0853896670bf40164a47948e138c51c4b31942216f45094b2f887e160c2b28538965b041408482089657044408a82088c231b2c3084653831a194a594c0e50279194e0a281708c671b2432946318c661b4430545998af218c431c85e50bc21b3433f83d107a6143424c8598964f15ec592c55d0b652c8e183802c8d771b342f286310d76095424f851c892b125424d851d04aa1af4362863496431b743184b1f8dba1a3a1b5c5df0dbd0d961b2802506d52bde57b83e6963b0d2c20a4b1b846e0a6222bc43d08ad2c662b78538962f161418983e4962b15ec18785ab0a260f3a589c6e7053619162f18644962303cc12e4b0f8b2e126c12a45b18af616c2584c57b16121794366824d0c66177c36f85b0849b095c287824c961b1b7c585c6d10c652c262bd86310db6095c28a85ae960f072c12a424d84b2126c2c9424b849a009c1254b058a7a13342c94b038a8209042bb4b018afa03cc12c4aff8c7e2bf636e86da95f70f9429b826c95f30f9457bc37d06fe005a57ac5690b95122e0108027038d1226244802b0915) (ReplayFast.packedGroup 6 0x15262a485a69a3f03ec07b8016969f2d3c1de4d1d8c9e19d268dc963052a25a259fc19102e108a659f822901712d4606b8b509a3305140ab4d1783be06a41334c0d88e230342354d1588ba066422b44498a7e1122689c07700fe0cea688c06f17e913be27a84ef097d306618983e2892f12f40d481ab092d1ade1428af48a1330642d545078a121294283443988721ada687c0d90175343629b83d916af2be413743d596ae0f52685c59116ae27aa684c3fb0b95341e17c82dc9a0b02cc4de4d0381b602f2332c6650d9934061bb83aa95f70f6457d457388f215ca633c58718cd33fe1fa8b4299fb17342d04cfb832a06fa67cc3f5183933de2ba8cf58d0a1aca679c1d904cd33c626e8b7c99df321c2d54ced87ee170a675c303059533a65e2829699cf160c2b48ce583a214e2671c4c706a61392670c56d0a712d7e2a8847916be16aa66eccdd0dc51a5634a86b08d8f1b1c370444988f2112266fc07d0279337634584e699b7151413b859298ab161c62a4b5f96be139266cc22716b1335e38d871907d61c8a1a0c099012e14e219cc34109560ce266ac1df035209b2669c2e30542029465c82b699a312b425e833c8c13192c3044ccf814207ac103875c999b137c2e54ccb856e19442fd4c8980563222664c1371479331e015802707853316073813c99872acc1478aa0986b039c61a8cb699830bf416e4cbf894a12c419e4cbd87721c5a65dc029027932e63288602996f039c1e44cb5964218fc14c4af389c62bca659c4c50a8a09e42c949e1841a02cc64189e09963152c2d3433386560ccc25f4ca1819e020c1c380b480db01b4650409b813614e2657c083014932b6229815a995711542494001814600040244ca98446086429c4229845214e22fcc6170bf1329e04280a4994b0e9c16b434385c60bac1a14b0d806601b402c45198a6a14a411945118a22146411bc5ab161a09520f7c19702b107260e4823703dd328e22a82ca994300cc02a4c9f8f7a0fac3da4c9d86ee0eba363c6850ae919b633686c699370dcc3dc4c9981c207e4128494b80d2252a64bc2f111d532560708208911f236c447846111e52f0e0388bc300ad324e10e80bc9923008c0108250991f087406d824e88c715645bc8b6708c532360d281ae991700cc02c4c898052093a643c6850dc132160a0814e8c630694094863104b12c662c381d91631320e06c80bc990301bc02d4c7f83b208c263ec53d0b2909ae134826b0a5a12cc2e24c7b83b20a141344c798bee180263bc1cb04e6095a638c0b30ac631c263ac4cd0b2d31ce04a80ba98e308dc0e4821298df15a414285c498db12cc1374c6b84ea0932634c1a51601319e0ec853898cb19fc631c6e50b613186184849298bf09dc34f46ab834a1aaa62ec4cd0e29316e1468c5698b309ec5a04c5784f6311262ac1d317d62d0258dc2791635314e18783468bc708ec2bb44a38bc6128a628c6250b55313e5f5826c989b153422b4c4b8066005a624c0d70171311e2b5846c988b074c1344c438056009c1e54c418a7a2e7a61fc3730f592e0e0598563170530f618783449877073412b4c3981ba02f25cbc19102e5040608080ff04ca2e5a61bc0e7079630d6012813c986712841eb4c3181ca093a617c3c50d8d30b6010836e9857074c1024c2981b202e2613c27d0b4d309607e8afa9847074c29c4c218992150c2c84c1f807a017260ec31307bd306e15582c2982f159426f85c296eb0ee4209446f88d611bc2528b75182e05b260cc6250b25305e0a28458982b0a9c16b4c1389be1594238846b0326124a608c13b0869276e09289da981f02e4005805c981b064c0b64c0b812a2cfa604cb6f079d301e15b8c058ca2007a519ca3d14660e1c4df42c189ae0b0422b4c038bbe1b02600c0db01712ffe07483ca97fb14fc23a857497f709ec13646a5861e1a9432f834697f300ec02e4bf784fe0a1a2f3c0b50c0a179a5fac03b00b12fce255859e8d370fa4186869a97ab0fa45834bc1826e29025cfc3ef171f13342c84b778a7a2c3e26683ed161e2d5c2c84b5d80e6016a588c4d90b3d2c3e1b983ed160f0c341e74af78a9213542cf468f8cf61a3c09b8412891b067424649eb861e0f3a36ec09501711b461fa837707bd1b2e1dc85728d93069412e46c580e2016a361c579178118ee2bf863a8d7f15e458744978b0a2bda24ac497092909362bc824c8d6f157c5c746b58b0a27aa356c58316b91aae2bf8b1088cb10e423246a98b062f5234fc57f160d1a6e2be8b9e8d33160c5bb42598afe0962224c4370891118e21c8462854b1b4415246958da21a62332c6dd0d3d193e356864e8c2b1ab430a45f78d5a17da326c6ad0cc9191e35f864c8c1f191c307466d8d2a19b2306c6950c191a3635b86a88d171adc35a46858d8a1b0a314c6c50c5119de362869a8c7b18f434546518c7a1942333c63d0ced195e31e86668c9718f432b46198d1a186230bc68d0c2d192636586848be31b2c32540098d920022251c6ab09450a9632482a4803f17c400f45ef8bde007a2f4c5e9003d179e2f3801e84ab15fc12a425d8afe097212bc57f04ad096e2bf825a8b2315e42c845978af2165a582c57916090f4e2be83d287af15f41eb43cf8afa0f3a1eac57d07a9112e21b844a889b10dc2264bc98b062f225e3c43f178d17862c185e096ff)) (q (ReplayFast.packedGroup 6 0xcd61f083e30a6e12f4136432d865a0cd425f4a8f951e29841498a148d2b130c23c84490d2a139a154c2a90591386e0cd824e9c1b048c03b8be29c17382c70682c29c330a34134445b88b2116c17b82a709ae0b0a70bc473029a116270ac1b90e85384e07180ae9c23037405d42b185620e02707c27f09a9345668a849108ad3836705802b0606055c22c4cf399e612cc57a446785a21a942334b55801e0e023a4c2410e91125e24b8b549c17117468a81568b5b16b42334c0996c60dcc60486de9c13188c3174e0783723372702c96918ba24e201ecbf900ba00f41364cf58a86380c67a8dfe9c0711e46f44dfb8aba37ea080c31309a60402700c4c90a86112a6ffc4791bbd37f62a8863f1bf72bf42d5437f862e347c1f083e306fe0c6400b431786fa0c5c1ef4ddf8aae377a6fccc950405379600a82af1bc937de097842e9beb130c23c869d0d16112418f84e49be733742a8828f1be1128e18784a3035d37c623c86c78d8e16c266ec4c30b6211e466e4def89a21c826f6cc6f096637822b0c4750ac12c9e13a85930c4a2c9a2a3c54708f208e26ddcdbb0b5533e61bb8cf89bd7132c38746b58b4a12ac35a4cf799ee139a35ec3610d79317e66d8ba118bd1f0e23c87c2847308e42ab8574989f161c62741018b0e04026f1c4b91bc534761768d1c83ff0b8c0ff45f982f217e26b7c17f1add00e6070803897d7161c5f54de9898a36fa670cb7319c1379626f8de49ae703346b94b4983262d2221dc301078d0a9621d82a49b4306646d04cb1850232c2656c199195907f607381fc843f035c10f4d7f883235fa655c199195532160bc8c848893130c2244cd9812e3362652c2f91949324e0ca8158929701ac4a54c5d81b6324a2acc4c518b911962ac84648d33137434c46a98ad21aa26f3c3011a7133362b28ccc97e305145f84b4b85ee2d2a6f2c5651819378e04d8043020533a613981b919d137861428cf29b8b075c6e24ddf847615d2674cce91af1121635186d90b290b0624282c09bbb126c11b4ddb8ada11c26ecc5ab0dc6188c32e81b309420d1a6ebc30907952eae0cd8baa858b0b1400780549bab086c5a34dc38816370a6e9c305078d374626c85a68c4f09cc3134da1860636826e7c0c90bd531360ab8c4d02b137360398bf499470c0c6514dcb8336122c1274dc9810a033c0524c1398261222591c19d1645371e0218041097d0dbe03e836e9b8b075400b4627839635e431381f081ff03fc00b4bb581b22ed26e1c2eb063e347668e82b69847159c5e44c038b0e308a5fec27904822f6c6018bfc9b8303e407a8b649b7f06e42734dbd888210fc29985290756152617c82d889ab13542a4444d8daa1a742264dbb9b6e04a26dcc37707f60f7a6dbc60d0dc932be0618cae9b6b0e9c05d4db381b6087405c4db18be636326d7c01305ad026e04e809a9b5b009c011813c9b570bac5c24da985f600b26d3c31d0095369601880651776364a6d1c41b0385182605a860905a53386008816d02de07746704da188aa123a68ecd1d0779367e074824e9b3b0c0c1634d9b80de01626ccc0e91b2f0c241e34d9585fa0b5a1e1c3010785364e032832100953646191804a9b1f01941918d8d8062012a6c5c19f005936261a080ba9b0f0bec16b4d85863e0ada10fc08d0175085e10f82170a7109460cf825083fb0c1421383c883c7051c0f141f383fa07cc29c4d83804200941e541ff8542301a0fac19f091d00e605781f503fe14e201bc037007212fa6c0c3991af535fe18280dd07320f0a68cc18d1a3135f61158b469af703746394d7984e61a7a6bbc53d0b252ee615582c88f832ee43e087b107de1e4a5dccbb90f8135d60428cd2865701e4195803900a917e602685f9190935ce04281eb014532ae1818caa8417114c1054d7181ba0e6405d4d6f85d211842f786198c3205926b6c01502b535ae0428bbd819e02945de83bc9ad30e8c04c80ba9acf02545ac415182f205040a84c1585ee3052591c07f164522ae1768b849133359c44c82951155359e1488293112d21d601d8b64903f207c43a88ab03da208a6b2c4e310c9358e40e80cf10cd1f0e23b87c29ac30c141e54d5f88ea1f226aec09f16c935466a888d505d623aa5e6cd53179a220a6adc4f9091120ae06980cb1055356611081709aaf0184024c0310091355607183ca904b01ac406481f9aaa20940f3881e9aab07a40f58876992b092c64a824e9aa706140bf88709aa30bcc17788cc9a9f05045d84d4b9a9617a26a6c06100d21fb2000c5eb0bd217d42ff80009a9717fc05447db83f61f6a6a4ccf509cd351e6a388a502f6224a6a3c18902fe221a69bc2fb1a6d3516014802b04a12d7e2618b5e91e31e6423a87968fb710f422188f08fb31f643eb84790fb51f6623a84770fb1189e59086269a87111c43047ab887a10fc3d584750f5135062948533087e110416c83b09a7f240447a8571116d34f6184848e9a6734ec4348d3310cd34ee69d8411081e23ba69dc8e7081a239269cc43d08820b1a69bc43f08820e5416d4d35841e20ca699c40b10c934c6441882f03d622d2697c01f0ca20af2696c6df1616095a695c8b5052a2292694c875088e22b2693c86911660a5445148f1832e056a46fc86f116e0a54453484391be23c41c388429a4b063c0b74d23806a2d92690c5cd16fd) (ReplayFast.packedGroup 6 0x1b8c13d84c90b5215ec21b852708ae06841338bfb051a03b4106865d0aa215ec6dd8457026a04c4148829318a616cc0d18d6f0ae92e862a587228ae715442d88c870ae511ae2358161059a376258ec27517b51f160d284568cb7174432d468d804a32ea2d6c48f0a0d14562bd830b0d1a18dc3718514871b16b41c6478b878a2c723c3c54d0e391abe13a8259174235da34acb5b04ea19045e94677851e139a32dc4dd19d918761cc81c286a3154436341b18ba215342a583510362145e3e684790f8d06c62a685d106a23aa429d85170f6e1f1423a81b10f91145e2a685d106a23aa429d85170f661f0c0d8cccd08460fe40d8451788f20d462e8854d06a233342448ad286a3174475483430a9a14ec21183f906a1128e1b980f307ad0d460d887b7098a06e46df86af06a218746468782836307941a884a30f0215540d844a3861e15e40d282751602396431b8517187e1314346435198b209ec0e08c1f12b62534149896a83631e240d88786868715342a587cd0f721f1c2be8437098606e425181a1034a31643c541b1861e11e42628e0303721acc3578cf70d2a19dc32d861d048a0d0c700834503620d4411c4ea98a4a147c1fb83df0962172a58ec13716391b6e0dc86da8d271a4c63185ab0cfe144c5ea4ea78a861644367841495ff2bfc2d8407b80f6071a6c5c3071b153a96268859e9c2f06e414d4149829205b26a7c65d068d08e60bc8d4e828305046b741c98a8218a434281c91c2e08e203bc077038d3a8e0768bfa977f38045df8c2097772eec6ab449f89a6127a750c0830bd92d6e13a8b5a9ca714f42f186c116b72c2c2ef8b5b0936164a355c43d0d552cd62c28b34894b173c2524ccf846a333a252c3f7094a167c743851f096233b2252c3f7094a12ac676852b07bd19f618283668a3b1594729449f86b6141212dc67d0d021474351849f04b53a7e1fb8c1c9bdf00a46f7445b97e2116a74bc2811d2d3a762e78af69bdf00841b44665869e13922b0cc210cca158261dc5d107f233c258fc1a504a91b6e26386da8117022c58f4b2785ea2d3a045cb2718761354045853f0e39022e0458b271876169c26a86e10d0a1c746ff8dee81171b8431681cd0aae08ec10882130dbe2c2c59386e70c8a1a14314853b0a96377c2f186ed05ea05fc064808a8a2313442e985a4811709cc63b8297053214440f8808b00ce17b2593c72304ea2c9a74dc3b90f5d3a665538aa1081e286a720c4cd1c813a5e2a585a28473150411c45738a7e15ca1b5c36b0b551cbe059872e9d2b0bd42f54dfb8476084a593c5570a7a2c9a21cc477087130ee1388dfb039a155c11d873b0c5a084c31f8299024a30ec35186e70b612fce1f083e30a4a2fca749c06b0bd12c9e0e68b269d233a3c07484309d1f10c46e9843285ab12042b584db05aa11aa743ce870b3d3a3604b80be9d07136c7414e8b8a4a12ac1f24e8983362cf2743c52507bd1a6628f86988cd70d0405f45ad8b5a19aa741c4cf1d052dc60768b16963306945b846ab887e12244804237834a08da24ec37716310976079857f0d56097431a849d07ad3a162a582810b4136e66dc8d089d0711fc2804b7186162dc222bc30f0d190c662678456857f0afc15940fb81f60c641f347d788f21f5a242c277090900d608e8123006a040a3b5c76b0ea507760ed81dc96fb2df46dcc4b11b711dae1a6876a9a43159c1fd8d209d03159c29c4e7f89a217342cf41f783ee14e273ec3fb168539ee25e83e49a13159c6844e798b46176473bc4d10b4d39d626885a49bbb06e439c47079cca1c1a288c57b0a212c9e6ee8b269ce71b34738cafd0b6139be2b68bc693d709d4584436b86d627aa288c5110a3a1cee37085aa8a23127c2884485890a1a7a378c6f10e7539b618083ca9cd70ebc1d6837905b139a65208aa7052a2a22733c18f037d399613a873a9cc709fc6124e6181fa315a72fc3131b712e6e0128b9a9cbb13645cc4ded84f637b25bec3fb16f91bc613c86f09cb7307c4b9461f8c3e06ba72cc30f01e618ea6afc2ff05951cf66af873c9caf026c6e381028927375c18484929cab0a0426a4e5389be11aa728c3010595393e1398241196a35e2274c1b909d133a61208ce8853b04dc14e4e4d80de015a2f1c5570bc52ffe6a28bfe9c970d6c2698e4986260cf2723c56f17d51aee11d8ddf052e11cc0da85028ac709d42bc81cd0ac6125435d85929c8b12d429c4df79bee0a6a5fdc1d317f5390e29283e49c830c2c3464e3f84ea13142c98e3d8daa188c71dc1b919190c9e266830d064d05be0a2816e9c7309ec6124df79bee13a271bc0fd19fd38d604280a29bef0d246fb4c6d83b20a1463686b699e70a146794259834a0962160c54d05811d0e2e987429c670ddc29c41dd83ba005a718c2c7067138be26c8cb08927009c2494d4980da046a24ec49d0a39151e26184791a92151a385c4df0aca11b237ac6f50e1609cc6bc82410ba2173c590863f0e820a5a37ac5cf0de938b604780ae84bb15fc33e86810a3a1a8c24f825c85870c0416146a585a21a9421c4e2b87ee0dfa714cb0d023d2d565aa81028e17173c3854e278026040a712c293144d2cd62698b349c4715ac5e34e21804e00840df461f96de187a70fc19b037d3876149896c939b02546d94749824a2732127c0230042093a29bc23b0e91))) (q (q (ReplayFast.packedGroup 6 0x226c0bd88d317da328474f880899433a4c4044bed8186020c05a83830a5214d4297843f0a4600a40748bed119e32844654e9f8a5214d4297843f0a46009402f807317da3a7c2f44e939d2621840928bf5109d3a4e09e841d0842233c46682f11d253a8e36288089cf705fc2f44e099cea39ec46a85711c12233a74fc8cd05ca232a6fac2e11bea0ba41cec39d119539ee73a88d50ae239e6467842911ad39d621e843f1ab6235a739c80919161faa72dc0650fd6202425a84a7066e01b272ccbed1195394e03388028f7f064c3df4e458ffa04943fc4e4190460a544104e33887e110c0c781709c13039c5c04d359a6a2172702c443088200ec701c08f002d380621f8443032605c269acd3510b137fe70088d8992f37fc43142f5992e0bd417988e4992f325c4794e0191d611844464dff90b211844364c21863a0b22226c4c90a8611346104df585de0bd44674b3f887e110c59f4ded887e110416c4de99196111c43d4ddb884a0f2a6ecc325179536fe48088d7088e22126ddcbc710d935be1848dd7004e19926b2c3091a55237e25784a70a02141446f8d43833e1efa695c19d0cc9347e25385230b3d34263f58323119930fe20f88fc95db2bb469c484b8a6a12dc61f48499092212c14a884697fb154c5fe4cf78612199267ac18f16e532ee01280230cc9315625784a70a0210ac281439d887e11041ce82da90e321c4223888a98a30fbc2cb4c4985fe34e261fcdc104d92f3e21f84431a4a14625e3cd4310ad1aa625a84a70d512e3e2218441171d2eee2538523022a169a45bc885116e07ac4184ba1887e110465d4b8f9a3e2e425bccd2b10d9226644c885f10ba0a3c42d4b71887a110c6494b6790da359442d4b1d916e0a444374b199102111c4684aed896a10f4253844105fe0cf41644ae390c21fac427806101962eea43ac09510e925ce6c1830506d91f162b782850b8d1efe18386648f7312b425985008f6f068c62a45c787f2171a3d8c3050d7a0f2a3c3ca4115da10445734783881e103457146c79d4a0da233bc7810a7a13142a885b10d8e19dc3714781898a39cc6bb41db8ade076c29c477585262ab23b9c08d18911cbe10a8e0903651b5609b8b1a84cf04a418781a501e6099c72c46d387da2e3a232cb7916ce1192365c2f905b50f9e2c28e4507cd05ae26f816b1bb51b260d281af179e2c02354c051067d199621f843d091d187e0d182811cf1182e26285928bbb06640ac41df83be06a4137457b832232522bcc1a3041208140cb8c308a9b173473a446f8b0a38ca22dc47f08de116c23645178ba22dfa1a1c5d117910a764b98c37129906c65ae86c50a09068e14e87871742068c58e86cd0362068c5d08787099210dc58c870e83631c640d18787174213242928b710d5d068e5d0854d0a2e0d0c0d881a30f0e149429187890f06137409b85790efe2cd42bd8d0903861e041dc8e5a8af7307460f83fb0b7a070c2ee87808af313241f7834b1d4d158613a8e528a9b0d0c3d8834303621e143c38ba10a4a06942648579086e09d43578bdb01da1b547208b170f29152e36085df1639145e3c38ba10686145c23c84c90e36199435885df18420fac38c451797421e1c23c83430992145c2a586d50d16199438d454b97422c743c3451797421e1c1a181b1034614ec3c28e0308f21acc35886850bbe1b2c5cf87811cbe1dfa1a1c1b10e020a745d087870992068c21b82751aee1b5436686230686145c3db81a5163213742e887930af606ba28bc51f03462e8413a8787099235dc3668343086e149474f865b16321e6a1a1c6d50d162e847018786853b06c43c38ba10e0210dc2bc84c904ea35dc3e286d484cf0f5c149861e825303cc18781290c162dbc58583d70a361b220d8cc3f053a1e1c0d181b1050a0d0c28b41b184ce068c0d881a31bda0d0c14e87870a2f1c8467a86f88687068c13385d10d521be40d1851f04ce30ec2e8852704f613742e2803d04760d0c1e9c0b31c090d0e0d1826718761c5a14ec26704f6068c2a585270a3e0a7426e8c3b0ba21714354877b007a08ec3978e04853b1e1c2a587cd0986153428b81a30a7636fc35986851bfe1dec142834284cf15342a5829d04ce1f3428b85db0346152c3c384c30a7637b43bd8557037208ec67b426787a60a740d18787086e152c26485db1bda15843df83eb18421b54366867b04cd15862b08c2107d633d43ba456188f231421e9c29d03461e1c2a587b70f7233d42ed8ded0ee50a7638c829d17420fac38d429d853a2e82133c57d061e115c13383d2853b158438d81a30f0e3084366867b04f60a7463d80ed061e0f4a14ec6f903461e1c61086d90c8a1b5c1e286d30d0a14ec11d8ddf08e6137409b829d082a06d41a485070a0616f42568c588ac3068c26e86b70df21e1c61086d30d0a14ec11d85611bbe11cc38f85570f0e3084369862d099214ec28f8bc702c2084428d8d0a8347068c39246cb8aaa1b2a65dc2fd05b12c662bf8b1895870a2c5614c8d89a60d6c1898336990f12f419b4c518daa1a2c6f4450984ea142233bc68b0ced30266fa8c08987f14942d9446b89b611ac71145b381fa39ec5fd41a38aa21e1c5d081a304ea16ca0d1c1a30e0116ce6288bda8347068c5d0457b836a127a133c1a11d45068e13d8c250e3216c436f85df0a761e1c5ed86e10d0a) (ReplayFast.packedGroup 6 0x123467a82a1070e325c16986330cde0ef240cc049084210ac421880511f50cee40085e900ca012415a84b5094e0cec41f88d911ca0e1c02488e7100b0c943c84801887e110416f47df816a1df617c8d408bd3017c02d87de85eb017c09e42f385e601843ef8b5d1a990bce17a82f300be322a17ac8730efa0bd4246805f0bd2066c40c84fd03891df643985491016012417a848d102e110c21e8c930ffe111c02f843f060a22e43fc88ad100211845d58bcf100a083c3be48b990e635fc40a48ad9c662eac5e7487f80920ad46f4846110e121ce0198b8d05e9152621f84410a911236183848c85eb394c58682f48fd705dc0c481850fd50ba621e843f05d1056e21e844302ee06040ad888090c313dc1b64857901634dc40a483d98f23632051c2e5170901260518de70091202621e84431a8e324c5e647eb887a110c0ac88728fcf23cc0c2887e8d1b02142f64613833e2e1a024c0a3087a11046ce80a31892012217ac06700c21f9a024c049014634ec17a861317da1a341798809101e1ffc0698185003e195c4068613087a110469c802505920c741ab84e1038e1faa404c68d102d1fae27188028fcb202446e468d814612d421e84a708820b24586833c8c2700ac69c45f981a222c22f9c17716e62f322f4c817101e15c440242f380d22032024c0a3107a01220f7c42b09fa176a038c03300760482024c04910c2028c346842310290126051843d08821ff46ce8c4910da07bc42b8185087e110c43282f30092379c433807110b62d9c456806b0bd2184c6e788330be606446ac45f390b232140f28b508bd301ac33188691bce219c21e8441081630841ab407190ca01c403287e500662e32038c1ef19ea01c40248e050bd2322c3f245e9908e21b443282f310ae061421e8441006217e42f485f31b4e0b222fcc847006221646f38867019220cc3f5831d16a207942fc404990ca2c343f28065103a21b417981ef10ae061402488751066030c21e844118422f2a024c7e5103a211c02485f50bd6033c6f38866915b217444dc57110d907be43681ef10ba379c2b8886683df10f422181ee9117067c59e486190c2028a43cc4af087a129c21f84891a561412430c819107b2c3457644fb81863a82246c43d087e13ec246482784422cfa404c8ef070e2102346c68d1a711fae21e84410591150e264854316f51eee21188ec8d97025469140a381462024469841b11ad028e051880911a6107c46b40a38146209c36588c5101221e443088cd00d2233c17880d311a2102405188270fd63424018804b0f7617d441e8673043e0e0c1de48799012235c21188d29013028c4138809011a035c4688b8f10f1202641e880911a2028c41384b50a6604141f282db896a129c29182da90f3129c5b280af0d5232c43e0484f993e1f2a16dc11102260b6a404c7bb10c10b6e19f82da8fb3038c18283c88f77028c41381250d97213c70288088c0b10f421f87d88bfb02345b2439d811a35c2174c4f709110b6e2d387c0816b10fc22086ca8147028c17488ad030e060c44d8b7110f1028e3dd82e9115a03341ce883d01060b6c05188d501690b6e17488ad087a110c0f28ca0816b020c46682e9115a033421f84410bfa18043028b8505c2354417288cb05b60e0c05a820d041e3804445439d901222e430082e9115a033421e8443073a21e443a884f010a028c0f2815c873b22e430087bb119a2b8c1ce82e9115a03340f580a3000a2ec2571c05f00ca39ca45cc7bb11aa1eec466839d05d222b40668b84873b0b8417882e5073a233a3ddc80905d2028429a85230f76081c5b8889b115a10f42218073052a218446b842b027a009c0ac47bb85d222b445c87bb10c122e617488ad1c122b8c427808505d222b40668d57014618042fb889b11722e443f548b991360ba44568115051e22e26abc2e9115a10f42218ca183d6057443c4ae385d222b45718861194207a408488b899430ba405085350a46328410386ec994310f4221815d05d214d40508523040a3284571c2e9115a1eee14a88d7113613f40e046078f7a11d43dd42e985d22b8c3034ca182122182571cdcd10110ba617485f3109e23143f58b9115c6226a5c8c06300912b8e57188610c0e039442782e90bfe2e042138dc9119d2b8e42788c50fd60ba42f98d56918b2c34404460790122c346fa8b910c0e222c650889b02f623145714df597f220225c8c2e911aa17fc2f984b5094e37d43f58107109e2eec46883371722372473c87c09beb011c6fa804e994332844044df59a122342650c0711c3d2fb621e844302b1235672d88cc918b0b845f642e985d2181e0c88b7285d323143f5888b0c0e20f40618df505d217a405085330a6a3a8c44d806710c2202401981071ab90ba621f844105c22fb46a188d505d20b6446548c59116181c41e80c31bea14a429a852f087e148c65088c5005203a407288cf10c201842f482e71a823962650c02500be17a45f6807310112fb621e843f1d2523164458607107a030c6fa8ea31136328446946078c0e39d444d46078c0e017c0318e728c0f222c0bd88c50c0e10f421f8e9f0bd20b845f64e9f896e033c4678d67050e2fec1254e9383ea354273ac0db1c36181e303821d118937d60bd817f113639d446a4bed9bea07d446a4607841a222c303883d0186020c05a83831d46)) (q (ReplayFast.packedGroup 6 0x8560b182d1042919ee127805a8c5f03cc33d8b2118662c022b6c1a3087e15b467244a181ca01f46c541f7834607da10ac2150e5e18bc2508d4e911f033c06980d51329223617e888a90c30c1c430445588aa2cea43fc1a3184d1a7e139869e904b2fc40c9882487172ea414c80c501a60e2a438c953024a250a42fc1930059051e0a3815c90b30dcc38b4857888e1c722aec9ed1402138c50242118aba0842423c085010626d22c5cac115a6111c52a43cf893214342c583ce907303f45ab48359ce218fc41a483783aa056241ac241053120ce1bb866a905332d463b445f88be058c5cb895917f2017402d89e90016008403780b9141604944e246cf93c6317455444eb882a1b3c2cb44c7898e0d4c2754653805230b218ccb3b0ca611fc18c40af87ca024c057482583a2080c0ea816c8d2f01946c6427784ee1a5a410c30d16c63024371478d9b260c8466541d183a2080a369c1950405095e28d825687ab0c3436983ed07a91d963c68ce90ec9143e58f850f0c15206e13a881a82df06340b74483806e01520b4c169090639ba34fc29b178a1a7a40dc4c51c7a165a40cc36318211afe58585df0b2a143c35f47f984f61fe2407c2d112f5202e0488e12863731045c98bdc810f021c052404380860c6a3fcc84b0ff119ae2c18e808a6314cc29585310a4a19aa403c3051745116e26d845a8cb3039432c480381be2e02400c5571bf503fe02080fe83b7110c0ed47a78a7e1e9a3ffc1a3165900761fd801c816b173405a45c78ace171a3fec1a318551fe60d18c028fef068c67342038346080a104c1a3041108160d182048a43068c65640398a42148c292851f00711f7e1c189e08d87068c36147cf83462caa242c5450909115e2be84568f5314fc6f947a78aa237c23cfc4b51bc508be184819d176d000e19085eb0bea012c001822e8417068c105477d84423002051c06901451a5e2ef8b0b0396336c24d8254889316c434b84488ef3020c0618cd28eef034c06885768d73102c51b465f983a306467c8c15174e0be417d8339020e10ba07fc1a901fd089e1138538840f068c1034659992204f232ac21d0495186606d8d69195202e405e83a906811826304891f05ce246a304c2e505e224722f4c65f0d7116462418bd68903244c4958571124911be15082e3057511761508d84884f0904054436d81c639b219dca2b052a2a72193c2ed056d075e0d181d704110bd66928232846f120427f422f86420bac60341ef8ad20a1411740f7861a0fa45ce40b589a21374280409f839608da02fc5b10c4a3102028c4cf08b9011e06889a8803b159c64e40198ade068c0e8846e800b0bcc2998535000a00644198111020e027c0f787f88033001400c810b05e6044429a84b7022e09b425385230b4e1ff40f780ab10be006e376872304ee1c0200cc00505e600640838b0d0ff9006600282f30a6614d404f81ef00be14cc29a809f0036001429984b507ca01245dd81ef003210f422187f71022020c00e8c931006209421387c1063a334c42b401d83de204408a8807177614d422184410a462cac028401b800a12d42998535087a110c22085230036324c00e8047013e02d408a8bbb16560f943fb8811100e01463ff81ed0eb21d8c00b83ed00a21c3a05ac2f300bf3914423404785e6041c3fe401d800a017c299853503de2fd404f401b8a66148c002804705e614d4253801b10b6219c40e806b01061ff4432854903de1df4431809f01ee0e1c08785a70169006e00284b50a6614d40838bbb07ca027c0f7801b101e0e1c00e401b80360076401880b0fbe209200dc533000a011c00e8529059a0ec400d87f70106203c03580b483df110c2208c4a816b006400e8049087a334c3d48bbd0f5e1e9c1f484cb0a7e164432c83268037228441088a301062ef43d783eb0f4d00162f4806305ea0db43be80b5000a227441b88a1070e012415a84b5094e0cfc40288a2800b0db417a877d016a0cec179805f00920ad421e843f091a07bc002820d1c662ca4419886710da325c43183870f9e2dc45e3400599ea07bc1b6848d05ea1df405a833b05e6006400e801b00be01243bb8b2910ce216464b886305420e1c16986090caa001430c477783de0cec179805f165220ca0f7c36d091a0bd419d82f30ef207bc3cf885c83df2f3c719848d0a461df405a84a716e21ddc69f81ef0226169a3cfc89b10cd1de65e78e331a6a1de45c0477d8a5214cc3be83b08ef32f3c719848d0052037c6a08b71016a1ddc3bc8535087a148c422881b106a20e43cf8cce8ef31de4449820f11691de605987aa8eef14d42918207087a10fc3bb87790e8a21fc698436d867617a4031806505e6017c29a852310ca20fc44f8cf5111a2ca44578bcf041e04f406f882916e2081c43e81eb0e890bd61b685e900ca0bcc43280e706760bd21b6c05f067633141b6479f80920ad422388711a52083c41a436d860a0cec2f4806305e6017c42d836d09fa21ba19dc5e905e60cec3cf8427083221aa3cfc06505e6219421488ec867717a403282f30a5214cc19d83b1075e15243dd8864867717a403182f30092200419d88ad0f3e2064419842110862014420479f809210fc43388a10842123467a884311de223c192879e915b012415a8873896a129c19f48198812018c1798019003a012440c885b10c6) (q (ReplayFast.packedGroup 6 0x130c38e443b8402057a130ca45140604944f141e1921e0c9451840538386014c25c81e101c60984747435d9902262219bc3091a2a12220e3c1c7150d0cb648c8a4083fb2ba45798a8a83c307f458681e0855b01ac4b141fd923a07f425c8053055a070c08d843306ba2fd47488961172a259a0fec2ad01ce07f421d42ad923a1384156830513360da2156c2ad16a612e40298c1709c2265425c8261055a266c5fa84e2855b12e40298c1709c226544bf42619902078625c8053131106b6031806514fd031e2b4828680a7014c063810b035a031c07183c71ba626aa0e3ca4b10ae29da0d6c053018e038c4cd8bf509c21e441e383090972264c4d340c784c22c3427084b900a626a4184893f04c236042c181c31326266c6cc899507ee10643328c61164a137c2b2810f12f20c7426b81c703c206b419b82ad1226031c397832d125624dc4d189b1123e07fa196c951113625a20d6c32d182a06b423841e189ae32ac2298953066e026c1ed82b103c214e24bcc99b00a62f8413049518c0236ac4bc463d8c7a180a43cc99b00a90986029898b10f2014c25c84e113520c244ca893f164a048c13089ad132a159426f843f0b060ce42288c1512a1114619c84d708a2392472b49ad8832070a4d5c301067126a625c81c31326266c20c89a789c226aa43cc05309c2269c0e183f7001e361c43c8e9d135a25461848c1290f3070c20e8053134e13843c884b90b0625442df89b7061221e44d481a3013624e43fb8286936f014c4d6c4b909c21e444cd8bf5132626ae0e3894e93530a0c091495192a2014a4d3c1c3083a014c091826112a325444c5c99b17e9254625c8976928309844bb493987b22d52344cde50701014e34481c3083a1064029821f01c612e41e3830112920ce221dc43b067101de10f88ac80a712e434481c3083a10644a08b0d1326138403b8053127203740168309129d0cb66f3832c9283070c20e811a8ff739143fd493d85060472489c91312792476270891c926725444a08125126524661498aba920f0a4455345c18b8212fa12ec37304b915760da890689c726942ae8125123211ec27189e48d1313844c5868901c62e6c1e3495792ae28aa4c5c68901c6365c270879112fe266c02d497f8972253a4abc9db13f91a2627089570386264c20e897e87e701a46d5831f0d120fca4bfc0770235255e2708791038610744cd89930972046c586894f061200b406e8934929f25fc4b184e3131524fe20e8cb68f230c1420c865307911a963c987910d4a1e62498c94f127e04944984949961a24d249ccb0d097224d64ab8949024a24e2476c8ed14fd11ee23d89ec90e321c449a49a5948e284a25cc4e11b46070c21284291326266c0e389a501c600b418484b9021a2fd44b08e1d146e138c52144b9843e13840e3805b097126960e189931336269406e802d0602173c21484251b4635ec05d80bd18da002c04c89a700aa047441b87f70505269e4d28d7b038610a408d49a5933626945fa899b09c2264c0e38da3037225824d2c1c30852368c270811b161a266c4c981c7134a366448dc91b12a926960e184291b461384586899b1326071c21284b8906f129c25a83368403081441b8200934314d42998d5c933b371410249938056264a4cdc02500420f1a4cac3090922264e01383c6923b2e6c24583c6897312e44aa4755845605c223bc47908ee1e82063c91d018d00fe01f805c8ea729c414a8a288ea31d543a883eb0ea525661428c7e8d3f06e434f4923924606e45394947944629b414a8a9683cf079c4a389ad03d629420f3c94703d2079c4ce47dd88ee11e43ee468d81961a324a3ca4f134e07b45484943801a25623ebc1370fad247e0c381811335031e48f898d018e26523b5c4e1069e1daa007c00f1c4d12e640284b9128e138c4a1498f9b761c724bdca7115a6138c56449598022040a4a9c4ad190d24de49589a1126e26924a1c9ff024a2772495ccaf1255244e03389129237250c48d493d927a244a4a5c12513f524ae49580a892870a544b3491d8196247249ec06b12a124ee6e38016828f051c0ae84430a7124de14789aa925f111c1778d2e831f063c016492b925627040f689ca925707a40f589c2925331cc4f6447b942604944e440038642364c00185f508f6191c15e4047911e011a491c34f0fad1e36175878c923f033406580c3136d12e625c85bd123522b6456893c920f284c535829114c9240e483895100ca240a483c06100d2241a48ec0d1018a263a48dc8051275244e4a5895c8faf11dc3eb44b9915a24ea09dc139027600b201bc4df002e00dc6e3811a895312a425c833c836b06d44894919940228e409289de92272f9c149828f143523b655082951471235606588d485ef0bdc01648d78502176a46ac0cf018626ea469c0c501a6264a103c443094e14d462682068787039c1e148d185d63692466c2eb1199233e01888cd85421e32113c2270171232e50c8a11118b0a3c50f48b996a2068c11348b594b605ec53243db897e0f6c72b446f997211ba457c3a30a61104e0ec8e46847b32f42094213847a084c0648576915b2534092892e844f0e4c113480592aa049449b4771864a20140598770913b22744568929063e2462456c32106462b7244ecad912460c94573489b8306061c526489385d6000a397ccc314fd) (ReplayFast.packedGroup 6 0x20c603f830517551fa644b8887030e22223e1c19f193117f629a843d088617f40ae46ab896e1aaa39ec28b119112de21e843f0f8612da2fec91f040907b610481ec896f10f421f873c808b12d425b85fd0d8a01122d0c43d0b421d723b8c8bd11660a3c451476d809220ec3f4877111791d3621e871c8b43012443b8447117d07b625385230b42012415a843d118220c44428dbf0e9a07b43b6492f80920ad421e88f916321c72171c04905c60bac46c481d903a334c431482381960344411489782fa05ec44b492b91f21034479491f80920ad42538443032e313242dc2f310ca01ac42d485d923e01222fcc85d0bf2219a493c04905d60bb4472482b9056358a491c1990405217606a80d310b922de2688cfc8633068c18c8dc50405064e0c98232916b22dc45a45c18b0e09942e0403f807e12fa34cc6991cfd21c64388931063e24ca490ce430b3d247e17182ed11b500de01b8052923b0ffc6118402923715bc11948d7966e0b622bbc55119de15da0bac17502d923562568bd08b23267c53081eb149105d62c8817491a71034593474591a623521cdc2410e890e461cd839091ab235446b80c91319223e4478a3505da28b2447c2f105d628ba023c047111e246a0b9c17502e6003401180589237285c06680d1132d20060dc86f28e8b08ec3a2474784761d1a1eac0ed07a9189663283d68aff13442e9859e870b14f41c245638b62189463e4385839a15842b18b5b070a18ac400425b839615042bf825a92332f6c38e44e389c61412465cd2d0b61201640288ca91ff12ac25884fe8e731ce45144805900a2a4c14a8a6891db2f0c26881c091af234c46a8996916f05f40c38a568ca734341f2443b8ca6337a0f9c09d1271057e21d81f302bd229e3fe800f133921ee17f8c1a90af01ac0c38bca8b2f165c542480b9532289414a8a6e900b0a4c1488a628e731ce44a589b48f3f1e7c50e47758eea29d23f6cabd05262a2a39cc12513b11c4e389834d0e711f5e16582c9005635b2093cdb7024d165e540840d14210ff62cb83fd081610345114791834633923c3c07917c11e1617f82f90565165e1fe8ac5081e28920a4c19102910ff65658ac70822289a1cac3fd10961e141ca83fd0a46129c2d38596872b0ff442583948f0b2e3c1fe478391f623d4206886e87fb1c6c3c2878307fa0e543c284d10b4a21fc2c08401026e1ae427684fd14221e44648805712a91ae635c87d68f0b30941ca4783880217642dd459d8b3a2ae2202ca29159a10345684395880a0a2c1ca476b8f061e1a2ddc5bb15e10ff61fe8c250ed61e143f6876b1cc91fb6202828b15551dae3b585d717811f5e3eb8a3e8fbb0d7c1ac802c8faf2b942088aea8ed710143b5479f951e0a3c50747838f0628f42058a388ed7175c2dd46b98ed61ae451d476b881a103c57043fd99ae0ff42eb8af08e0f01e424145bb948a103457745ad8cfe0f5a2ceca1f081a2ad22cdc40115e1165e38385d708022af2249c4ed092515b625584b10a0914be024892f03fe21ea285c049056a221444a88b71b7e0542275c3330a09138e26d83cf0b5912a60248325063e1fb2249c4f3097d12464a1800f012a24ea228c309060a140a1e7c309060a141a13bc2770c822c6a1cac13714510cde26683ef069613aa180c597079e1652161c50b162a16520fec1fd067900de01b84e1044b122c5cd83ca83fb0c4471841f795e22ba42078a4483c70a8417182d283b707dc0f14133844a0522036c805128900de01b806d0266012415a8837028f347c48c88fa826701b402482b5006e13841828133022a21cc1b741339a3e012421e843f09c2229c47d886f0d56062417986050fba04cc1f788ff03fe0e54471406d80da0e6406e8147006e375c0fe414780da03746b0406d986e076c184806d028e247401b84e11b06375c01380e301d2124416188ed023639a43e0858506ee2df407e8bf512ee25a412082890ada1daa0edc91d006e138c6c181da80db051c48e803709c22bdc249803705022ffc180806d10ad0c0657b8e51044f22743874147986e138401b8147061224746c18dd70926009c07184910ad6089c161c10f1291089e65f84a9023611445fa8940828f247401b81471b0600dc19c83010796038c08d81db97ea253a0a3c10f09c500de01b8533087a14a427088d70a4614bc0a38bff1b06331402482b5087e12244c787d716f100de27080370b0a0ddc2ec8db907f62d0c1bf859b01fa076c1434037986e13842ec82270ace160c46b891d0b36176c405827f0b3a16ec087809b1286003c3cf8e57006e0cf42dc82c31c160cdc4918ac88b7713842ed859d11ae17642c1859b1016046c48f8b0d115a03746eb897a83bb0774118422789c217642b3858311ae16f42dd859b0bb62ffc405827f0b3a395c08d8227161a246a113c5670b060374113491f9b06160c30e85b900ae22b248ec4e112e5089e1a0822692332e3c3e0489380ca224a0eacb9703a9011e065804688bb0b8c22e44678abe119a48bc56912b1234e06588d2857f0c4415f46c796221b1a235c56b08d5243e1458ad486770cec53a48c585f60b622cdc59b0bb5215e68d89a4907b019441e44d789ae2b94493832115b51e464628a188e5f1d4c54d44d789ae245c18f892089af0c8c1928ad683ab2fc40ba81d5040512e60ca843a88a7))))) (q (q (q (ReplayFast.packedGroup 6 0xad42538443189a012417782b51632220415c81851809007e0248cf711f20bbc21f84430182038c07480dd105a22cc42080830316179c106820f02e22242003c01f00920ad40a38873063a001421f843d006a181c6998007094e110c2208523096e0d6416c81ed0b4e32c4354811702ba2d94415808104720bcc20688db0fce07fa11cc81d009107b600f8005087e10f401a8607171e213c0c7c47517661f1a0a3c005087e10f401a8607003e011604a83e9171e1ecc23a87b4803f00d40038049000a10fc21e86071a6621a4477854911ba0a8406982f30f060bbc15a84b709fa228c0c4801f0ca20aec58c891f1a4d00d6003800510da24ac38d4007800a012415a843d087e11042448007063a20dc1ac82e9091a350c3df82d90f0617e43f487bd11c60a840ff82d105e634744334007800a001c1748146800f0014699871a800b10f421f8523000a347c2bf8489000e107c28c4007800a347c291857f000e106c2e2400780920ad441b80051a3e173c392843f087a148c2bf84890b12102430884b710da23cc47580d3063e0fcc3cb853f04860d42002c035000e00140228549084a129c257850110620d8c29484190b8614cc18281ed1ba62dc40c783b50a162d443fc873c83db14a429a843f0886038c06e8b7105ea38cc2854045884a1aaa01ac007087e10f42448005084a359446f4007800a10fc22088c5000e00d402482b5106e001425784a7008a21b4432831f028213fc20d886a828310fc21e84770f4611d43d24045808a00d40248141063e23a20a0c4a7095e001c0228049056a20dc47e84b70a0610f421f814116e221f467a84471bfe1e820a0c049056a00d4003804511fa129c25784b70a0613841798d51081208e43318b710be604c42f54045800e12bc2538005083613fc3554007800a12bc21e84a7087e35942448505083621ac5d08005061219940bb8027095e10fc21e8489094e359428285d10e4a106c0fa803505c614cc29483c7076a226402482b5106e14a4299843d087e001c08b8b5109521fe43ce87970f321dfc2a9853d1bd61422003c85b0092208c720801f0bda1a34328800710920adc36584a8806b001447b841b11f500160028045028200d420f82e906b615246de81ed11fa1eac10f884283db012447e87ab012a210c19281ed0d961fc20f6c11b161a205201ac141000a01142e8872500920ad441b842f006a37b401482fd05a611741668049056a20dc0f6809509520c7c08588510cee049441f41ed80920ad441b843f03da23aa169cded05fa009402482b5106e0ec4169445d90da219418f809487632fd46a442d380920ad441b8817012a0c7c4064095887a10fc4784035885e012415a88370282001402285d109c21024257843d094e00d404a850316e20b4c4368865178e0c7c3cb42d385e61024002804509c217440a0842f006a025425384af0a06249c294853307622d445b887f919ea2f3410f8383051604c45a788c684730c7c1ab4095924e012421e843f1ab6216c22e885b08e6249c392809501a60ec410f8383047102564508293052a22ec3e188b0806b012415a8837028210f421f82d3006a21b4432831f11e100d602482b505a6129c25780450a06050441b8005171e10bc2e8872508120bcc1d88463070611940768dc1012a1b2c01a84a904e21e74584877e88cb20ac4938049056a20dc21f84431a922dc46928809102e2d3c297831f11c90b4e4938141008a13840028409009210f421f8d5b10b60b4c22ec86310ca117418f85f10cc20d5a169c43f087a00146ad885b08e605044158049056a20dc022842f124e1744392840908c60e0c11c88e511420c7c149879d0f2e150c3cc423980920ef45a7866f0c6608e41508dc305a6227c0bd846488c72e3c203423980920ad441b843f11b207b6231831f0f3105060028141083e23da0a0c86900920ad441b842f028237b40128029047207b44208677811a36d211cc6a517ea20420a0c42f10d223bc069804905da0bcc00280450ba212bc25388dd0cee0ec43b98b51041a079411c88f90a062dc467a88810282224211cc2f3087a10fc6ad88a3052a22cc3ed8827110208e444843b1971e14a429983b1080d19de02482b5106e102441686770d4a21d440846a59a92204233bc8ef00920bb442087e501062ef22e2c43f087a122428cc4b711f9011621f843d0912001425b8c3f087e10f42448611096e012415a8837085e23ac18f879d0f362e3c33b872507f21a92002c4af094e10fc2218431086a1aac40c835b06c201141fc8005043e17143fd810d021621dc2808e891a4a146458e876c8b8b1b1446f41ed824a214c7028810800b011421a86ab095e14d421e84a7088623ec002884b10ee140464981ec800b10d4355882b0a5212bc2e2843107f2152442e84a7087e110c41d85010d8a2dc46928bcd000a317469f4005809200143fd8b851bb2043c30087e1195e1f8a022c435171e1aac21885490a5212bc2998535094e21bc20383b101ae1dcc5a886bd048e011443b8203032a1402022c10d022e011446f4877891a350c2ae486f886a2e3c35584310a9214a4299840707060ec447d882b095e129c41d850116e221bc47a89011a7e0bcc46988271aa520ee24688de8c2310fc21e8489096e23e2285c04910de240444a850b05e6208c17786111cf5) (ReplayFast.packedGroup 6 0x176005805d12c500e645480d301a203140658a8314ca27244d18773011a087c111821900720e4c0b842bd804e00a409d40838186020c27d80a502ee180459982f70c9e2a3453c847d0579115e0cf8b3288a3100c2dd4447826e1c6a221c4d10b9a3a12220cb5105d6046a21fc21316b110f61fb800f05af0fe416b42458eee091414c443b860a376a213c213017d0fce26e86b68723204c22b4257964203cc12b862e86eb381c38e41b389a232c204bc0bf012e0e42096cb0b0bbe143a01fcc1f007d04a61878c69034a03cc36481290c6e18e431d80670c46197430683750366314c61e812d02f60b9406285e687b710dc23c86a687ab0dcc31743d3837237741a587148777093c4024217842e092a1dac23b0df90cbe120857686530cbc194817487631ce460789748743068c6fc43918ee6340c102438f9c42324c70d8202871b123c27f435984f61ff21a0c27b0346074c3fc8c4f06e20f5219fc1b90e690cce0dc871485b32eb42d8416986ee0d842b78d01075e0b6405b8168864f37344c440eb846603ac42f4005800a170201fc005007d0c760028e4c861300141c842fd800a23b20afc00502bd0bd6002870685e7001424942ef800a1e42175c00509210ba600284ea83b700140ed42e3800a3622170c00511710b6e00283da85a7001441942cd800a120a15dc0050c310ae6002866a8033001400c42b7800a395a151c00509390a860028dc68473001459a409b800a026a10bc005042d08a600284ee842700141a0420f800a08a2103c00518cd07fe00287f683db00141994057800a015a048c0050121063e0028b4c830b00141d04181800a0e3a0bac005097d05c6002853882d305a435e40518346055402840338a3600ca0aec20d01660ecc4de415b84761be20a3c2410e8d05065a38174827309cc41a40958ca6125a003c425000d018e2e7874280070bac0014049841a117a022c38307a500d62ab82128067157c1c6401f8196109a003c3050d8d00160028049056a12d42538523000e007c01980e7006a025403185a71776042419f8d8318860f2c0228da90f620b8447587f311c2233c42a4063800a00cc07380071ac2018a04ac033003e001c0028049056a129c2918095106e018c2d38d1f1776176425480370f350256002803301ce001c6b04063971e007c0038049056a20dc3e04035800a00cc07380071bad00ce00f8007000a012415a84b5087a129c2218035006604e404a81411a3e32c45dd84fd02ba0cfc022871b11e6220c45287f305da0eec03181811bb1050601a8033003e2e3c003800500920ad425a843d094e10fc22087c1109e0c74439810711ae05040c7860682830124479882f10aa23840678d74812b007c0038049056a20dc02280948273001c0028049056a12d425384b7012a04e45dd833f087504e635580070bb5025601a803311e6007c00388eb08161c6a01acb8f003e001c0028049056a0b6a019c43f087a122400f8005025e012415a84b5094e148c01985a71a3e32c45dd8e7f04e20ba419f84a90e4a20d43a74033803e2e3c003800500920ad429a843d08861f0441b88730bba350c08a87cf103e1d6c3b183eb0eb1007e003801f0066001407384af094e0f2c5c08450806735bc47c8605000a039c02482b507960c1441b88e70696050200fc01f171e001c002803311f202540898803006a1f6c3b84095800e2e3c01988f9009223bc176882d0c22025409c87ef0642239c47d84fd11461fac03184fb1082001406c800719bd04e600281150bfa24ba06ec0d919bd00ce47780050092129c29180dd0226041408885a710a61fbc018813911ce0c846c985f50c8e00ca09cc48d1a861dc206ec47311de012421e84a7087e20b406780dd0fde23ec1748d5b11ce228c19088930f2e056c0c08cb1177e1e7206ec005022a23ec21f843d1ab61dc465d8b29000900ce024843d0f2e1e4c3ce83270a7e13241518d0a803f012415a8873000a20440198d9a800f007c06e8139000e00140248185012904e62398005027214d421e843f0886044408a84b718aa324c3e78b89103e1d7c23a875c81bb007c02480dd028e1fcc19280070e1d051e00f804901ba00145dd811102e20c7c475842111f9037600f8007171e001421e843f0a4612242bf814703da07fc0898105109603720ffc01f0a4610fc21e84890afe051c0b881ed800a01240c2c325095210ac3fa4171800e14a42998535087a10fc3cc87970f3a154c29f8bfd0e9e1b0c3fc82350efe152c2ba4147803e001c0028b8f0a4610fc21e84890afe012429a8111020e045442580dd063e051c2158d431182081400d4147800a1eec47440dd8efe1e743c9827501e6213200fc00511ee108c47d4007800a012415a883708560d6c3554005800a012415a8007003e20dc1828d55003e012415a86a9000e20dc1828873063a001425384430a46051c62183cb08e6313407480dd040e26846e0810f0b4e207c00d85a0828f012462183cb19ee037441788450ef223f469b88e0803f007c0028147008b10f421f80450c0d051e00f8007000a360c6218cf710da051c33e88ea828f012418f840f0f2900d602482b516321d3200fc86905e6001c0028049087a10fc0e18d8318860e0c67b88f90c0e007c0168da9060a237447388f70542187442080c50696012447c886905e6)) (q (ReplayFast.packedGroup 6 0x4ce0e981a317e2059c099410b89ba01e42e5858307e6014408085d10132042a099c27b1929042e269824f1652015c08587f9034604cc04d8bfa828307b435c410b84ca01b2080c09900f213742e580510ba2160c08087f90346134c01f8359012204cc132810b055602b44a98cdf00d904ce2698239056205d2085c1d3034606ac0d4825f002e02441024101813201e426e87f907e601442e881d30346134c2c18beb06f205d418a810108b60b541638bfb04f60d640858319067213dc71141018e360d640808e6b075a009401482f9027a1ae2080c1d303462fac071836d17f6042c21d8338813301e426e85cb0ff20fcc3b980991b660d6203cc0510b6e316402885d10ace1c6c0e180790b6e134c25e833d0d72041c62b407980a216dc29585d106be01e462c84bd03560f7c62b8109020a2ca4453407980a217442db85670386101438d405184f6074c0288079184613742b381a3189e160c7108cf1030a31bc0ed8e1b08e2209428e405189ba31bc0e981a309a6160c2808505060e0d7c0808cf10ace2fac15c8c4f030a05d4174832906f20a845b4805102660c641018471167104ce0cf8c311116048a080c4dd093e134c2808505060e04042f08bc9164a09ac356852b198205040fa82bf01fe2472080c4dd093e134c280850503a631bc0d18583020205c42df81330282067c61881998b761c6a0a0c1d3040a080c0cc80ad0fb904ce09987d90409040626e849f0a562dfc57d83fe80f3074c26e8c6f09a6040466a826d028238841c784bd1c3601e41018195037e1f746898da109fd04060d681d30346134c26e858304ca04040ba831103b61594597809b0701076e2c184dd09a609940ba83110542074c63784d31c42386c1028203011e065400b81bf0fba0554012838c835b074c26e8c6f17922c9413586ad1a2e14ac020838f1c420b0470d82dd040a0afc701418f89ba05d20bfc7ed148905e605989d082bf28644e7812513e1055e0e08e15000501e623f870a80ab01e402a4151834637140b84133998e367a090c3f707c60f84258852b19d9043608684b10dea0fdc1f18bf9131104361fb86f50b0a33b42e4851f0a5615a410b85371551037e26e823881a31b6c2f480d0818f0fdc2e8865b018e1782068c30b069a0d1203bc0770239033e1f580f3019d032e18780ca819f166412b86cd18d5032e13a80f304ae1b34635860b0c7214342d640c9826e393a062ce190511030e0c3818b09cd02de08e812100ea04f2051cc291906159c1094089887e0e7c61c4083886a10cc0c08d9880bb11bc05240598526000a01dc10d1269003617880d50bdd000e001800d142600ec4b1806f01be04f201dc9630076268c0068a1300b227b44b1806f000633145448a831b9218045ae85f71b1e29fa02cc00d0146284a025c075198900e60718d671af6302c170402f81a63a52001c003139200bc01c8a83019e268c04680d514ca36cc53a403994ea00bc00189c919b200e410f8c5d134603345324039805e000c4e488a9073e0e4c0b881a316a2268c066865514c900be01c802f00b900ee5868910805f2a2c00189c9005e268c01c810513da2a24204821f08420e0c53f82f102220ef44888671064606b46d8402f80722a2c00189c90076036c20488a908420aec53f82f1014627b46e480851ad617fc01783831222343c05e80110442295c02c85ed1cf605e45468521149900ee532803b1b9227b401c80a903d20424535403b8072299402589110ae22a3430086150006272406c80750076020c1838bb510be05dc0cc8a57149a07ac0a888ab088a29e419882c4810700ec00189c901b2299420486030cce15c45468601115229fc17883bd0706343c05e8b85116a226c115820b045a063a01dca650096244401d8a7f00b32c34156404b8ae2180430a802f151a000c4e4800d14260c1c06c807d176a217c0cc8a57149a07ac642402f8c06199c30085f7076e2a2400189c9081229fc21a82f1064603641de8697070624a2001c0390076020c4d18003035a0222001c03b151229fc0018963161a366c488802f1b21000e204803b01462a2402c8a830106268c0018a7f05e203242fa86730779000e53f82f1019227b41c1838714f6044448881ad00620c8c02585fb0cae30541ab8a790f1a000c14f8d951519022608889108107028c4f68a890186022401d8a7f0812029430085f700b22a0c1788bbd07060e1c53d8c1514f20c7c34b891100ea2c3415682bd0105028e688896280bb2a0c02cc41d151500ee2108a8a8073284c006c00d025e258c5fc847a801b2a2c09b80c5150600341c183a714f60164173803900762d3a02cc06112222c344b1403b801a0e8c1d4803b13da016402e88a902ee028c53288b50316226c0a28a8d0416083c0b880b71692032c131813305b6076c227815e819704bc19d40a380ba22a406d82bb0efa068c52b817f04a22a3202cc8a9014500ee00683a714f60ea41d1805d115229d46d98a6500b200ec4d180a38ee60bbc5a8403b92c600e401d8b5d14fd01665328177116a062c44d81450eaa08ac5468469181900ee0518601048238d2006c00d14fe2d744b1400d94ea031454182f100d2017405d80db14ca087c0108027017e00e411588b5170a18044b189a300720164006803b13da35cc71a8a4d03ca055a062ca8b1ae2) (q (ReplayFast.packedGroup 6 0x104c146402981b6008401481d30346161c5a0826d01ae038414680cd0ade0744103816f04523a0c59d40e183a600a401080d7024a055a06bc1d304da2d044e680d70ff9036e01080290072074c0d184ed09ee13cc06e80e1019a08240ab80db004e06a40a48c4d188e2d2c1d6841f01f7169c2eb40dd815a1ff201cc1d3007208140748209032e1ec201cc0e30f62074c07180dd007210ec3dc819f124500e60718305007205dc1e3403983a609b42c38b410072041407d802301c60374182828d019a04941e484250ab905de61d83ca824b033448d40fb8322063410140dd81aa201a06cc055023d03560cd86d281a701fc67d40cd848e092401640c58672089a05cc487074102a626c83130a22392c2e9810f1241028e21184808127102c492408d8b06063a045c1d91071006e141801b003d02162388d9508d901d6045870080e7161407d407183721cb2032c5830145018625d807280bb069428a404b936607a45534031845e2c8c216401f803e2fe44b7401f803e27544f98031024a288200fc01f157900c6640896e803f007c0468a95017227cc018841d07320e746b889af019a35fc559806100ba012c48a4061952a05f40c3818b030629745358abf0126294a02ec8d107862aba018c01f0062017448a806500c22aca02ec01f02220172030c42101b901764b780711b3500c655b801f0062245408880b913e626bc042808d152a03540308ab105ce17b40c38183015229ac5298aaf0972111402e4061817227cc042801f00ea023454a80d501b206542f6817703162ccc55f4031811a2a5455b80d5017227cc00f80d900622ac41d381951b6a087c0098081135e3294559821506422abc05485ec806302e44f9808d152a2adc06a801f01b235a446182e700622e1430080611b9226ba030c21f04421dca018c0b913e600c40468a95003e03640c3818b015229ac55f806116462aca05cc01f1a2225ba046c01f11860aec2938aad191e317410e89cd1b5a0fe40624061919a2aba00fc08d0172034c558820b156e0654510808d00c2087c00f420b81a62ac417d808d1b5e35c2069ca2101a6082c54a8d7112de002c5c682950005082e04680b881a7023410f8ab705ce28840468061003e02e662e8aac803f26bc00f8ab681532a540c180a8803f288454a829514d6034c05c8b850c02007a05cca9502fa060c52e8a53028a35f455640a98416294a046c0b9011a0e6455b83a71562288403080a9081a2aea054ca95135e2adc1738a2101a60e0c05440b98172023408c89cd15590186030891501732c344b7408d81ae02341d188c3017208860fe8b50832b0bc40ca8ca51565082e54a817d0316297422a8abe832b0b9c1768ab1054e2aba049c1450126088454a8dd51559024e10581951186024c6704221846a002c009899d1a31085641e8ca683b704ec1b740a9877a19c433a85ff170a08fc0544033842a02cc168803281ef0fe45a140c387d203da031c06309a213fa012c0c304fa068c73b802482af0a345a04025804a1c82061c0250e42030c392871904fe144438d8c630cfe055c3768e0f048215441978351197a1c74239847508d61c7a0abc53b0a1a37445ea870e8187009413f854d0e4100960128e0f0e3900960618725004a1c6c2e78050804b030c20484e1004a17640ab4025844200940ed86f90dda06e42a342218e3211e429f84c30afa0d4c18681b9098e1acc1ed86850342377c37c827f1bc1076e717870e8187030c20485a909c217642d884790dc61a2c6718e5d0e1d030e38c853f03b6208423c84c30b6215cc22483510dc60bb406a868b077a1394061867506aa22aa0a8c3e9044103ee1bb80fb02a1088e26882fd00ae1412110c68f0d35086609b8b03185e105a10bc3eb0601074610d81d0842725844b3828f12d903de1a985e50cf203da107c761013e1e22103c1d9040e08cc0a28b6883fb15bc177402580a2173c012405189c20262012c70f0e3604dc02884e1037207040128b31141d00960e0871b1c5e13642c08c370cb200941388109022a07f410785b9063a256a107caf5174a32fa0fec1370b7a0a6c60c863f0e32298c12b81eb84821d2a012c1c10e3615a471784d91ba213542938025046216f45d28a851502102c53e402596a2036405b813d020e337c01281fc80a338bc27084d91cba09fc14280510b9e37840dc81c10e3612f40f58659020e245c06e833c83d704dc5074099837202620edc70f03b607ac0f6ce2f0dd907ae674870083b7383c26c887f03b6381c3ae41db84821e9c38e41ad9bde10d20bdc3790085030629e80c082eb136c1b08236828308ec022409f8aa209cc04f408b81161be2099c4c504ea206c0dc812d0c821ac414d840f09d104b613a812c8217235425087b8820309e46388bd91609030611d8694813307040014073896612b402bc07300ad01e60e186b880a309fc63d400180a2174400085bd0b6a1fe468683ff04f61eda000c0510ba2074c0d184dd0b060fcc03c80990202093c6448b2902162fac38d80c11cd6050400040c19886367a000c05107e6040464480790ff2042c1bc81d30b06068c22d82c706f613742698beb02ea2dac2e8871b049e015c59481e5026611c4711830908ae223443084f9018225844c08001082225f2000c903121a2664447800102f628220b3cbbf0e39) (ReplayFast.packedGroup 6 0x9d42b48583081209342c98b051642130431f82b705420bac0d1810303ba020404782351a8a32443a2829905ae2fd409a892d12d625c4052810f0c0219342fb8357009e1822030c53d04ea27d44f389f713f204c403482f100b61b341268593160a18e424c83570cfe198c33086730c920ef425183f080b7095c39a404784ea011c26282751aed011e36682570e31010e24c863a80831da4674878e80430084021805b046a07bc48b85d10082333420d841f08460fe40e08b53043e244c1ac80471a320184036880b0486251c1788d4b1259020e11a827105221e7a036c2350b21018612088008083008402d8235122e01041fc804303de087c1ac808b02c209043ab871908ce1d7a020c02118da33cc08485d100860102010c5d10086016c041802100c207041da81b9138d01865fc85d100860704036809a8043020c02d80430ba2018436e83b3004e00841fc81c50ea5018602d80610b6a22bc3fc839a80c3016c021806104de074c1cd40618106010c2c184b30b96147c044842f00c225d2041c043084632044ba405b8086020c62b805b0106025c04ec27b020a02e204bc08300b6108c04b408380b6108c0418c6d021233ca041c05b0496108c6408966808301040e0872e80b7016c020804312c9016e020804301060fe45a98bf900b5020e0218bf918da2d742178083077e0ec2041cc390e71016e4f78749142901060208c9100b6020c04dc5d10e41020e02080430ba22e2c036c1b912b501060368bf900821744041409784f633ca020c06d008631642da87f90346160c04d83f707f2107c02185d10b9e01040d48c1f0382005c155895312b61d04199833f16ee01c2036cc57008716f4142809700860274055827b00d902ae12580ab0ee6046c58689668157092c0af406d823e0474586877300d9027611a80430b7a17440e0809d04f6201204ec2850735010e640842b012e0a142db85bd0ba2173c021809d019a074c13d87f917f615e466a81ab0156044400b82ab09ae1c3a066c1c10496298c3a08333154a0fb419f8e3700e206e437681010df90276142809d0e3238e41cd409d80860a142db85d10b9e02743a083330a7a2c3c038834107350276142839b0ba20704215823500860d64088895d120a257c191870e808710ac04b85bd050a027408a8111008602e60e98578813b33445fd809d19a22fec1cd409d8496259a04bc5d10b7a2fe4041c1c112c201f60dc87208087092c1cd89668073178c3368b82805300a401c83cf03a6001428381a30b0e010c10280e90106375a021c0e31bae038c1e38181086500e6014800503a6068c2c38039008606040fb871a808700e40e18028807300a40e98005086603540e9858703460604016c99b037d00a600284350ed61c6a002c02d008600140148039072a10c42038afb0b65010e01681d300860d8409d80d501b609b43dc810b1245010e03e8cdf16520372016c005005200b420f85d71cc61002016c4fd005a2d74109402d80860d8c1b080cd06b600b427984f709fa00140e981a3012e11641d08d5f051a049204bc02d00860d6c1b181fb17c5010e0028029005a00e41ca402d89e600140d1842b01f50016002802d012e16dc07e8042812f3984016c0050ad2074c01685b7188a025c0828578812f001401685b70b6a13f42e88001034622dc01c871b0f82165c712859c805b00b400285690aca14ac0e98001005200e40218097011e02742df8d071682345c25e81ab01ae1ee400b82b31abe328c05c409d8862066204bc0050ad2074c102824f005a00045f14043800a15a401681d309ba00042c3826d095a035c3dc82f5060e1574127888b023100b6002856903a615e408280ad04da335466f80d704d212b408587b901c2248c09d40058b0e068c0e98171000a2bec1be8b7f066a03fc27983dd0119001600085870346074c0b8887b0052001425684cf09e613d4278826d1bc202741c08015055e010c06d802d0ab9010e0ac83a0805b00a404b80010f0e074c01c819701b600b400f8003052628cc0f08710805b0cb40e34005834622dc000858703a605c426e8029000a1f040168057130900b601481a30002161c0e9817107fe001628b834317ca1084002808d03560362014c1d3034600a400082b905a6159c1bc8beb189e00b4021808c805b074c0d18029057200042b38c4f17d6378401680f50ffa041406984f30ab903d61278197191230c459e8be2805b074c0d182030af6052a014c0f50292074c016826d005200e40d1858703fa0a8c0b7817702a6055a0bbc6bd19be114438d416f8b0e07f40e9826d168207440a5c14b02af03e45f44149805a055a07ac587005a0bcc0e9826d1682068c07a835b051a07f4151817a81eb13cc0d180fa805b035c0d18413051a00b2070c02b060e0bfc6268b45040500b662281ab03522fa425e802903a603d400b878501c201f406d802c81c306ac0d48c4501ea005c07e80290346104c03081d317d212f42c380e106c6052420f81850f720cec30982b28293256c70e894c824b20140cb858b0e3903860708e2f0806175c3ba8a4481c31e1420183bb06cd036e08287ff032e081206bc1d300fe03540df402983a6068c0148beb0ad606ac0d48be9082612f406d8021004e035c62280dd01ca325470f87b91b4203d400b82b3074a05fa06bc0290346)))) (q (q (ReplayFast.packedGroup 6 0xa545334035806a00de00586ec806b06cc01b8cb109560f7c1bb83e3000e38bc1b283171caa0b2438d80351b5a3444083807b12c2135c1994037800e187c0d98007006e00ec6d68ba51c5e01ec02580ad027a01bc4b883d312b5012e0038e55050236b410080e5186202dc1ec81fe807700dc1fd81b3000e38bc223836514461c4c1fe834b00a61c5201bc5bd1d2d00d6003807880630fec01a402d87de1c3a015c2750d7d0076003871a8017001c38d8137048200ac016800b006e00c427080071cbe0fec00e8b43007636e41b289cd06a62a7a018c0310e3100de00584e1005607940038037186e2ffc112804b036a1e7c2de8a188097001c61b8bff044a283201dce5f0e1d00b6005802d077215541a78218805b00b473180c90e0500b609b8241004a1c9c01687028017090409b800b079a00c601680250e01002e015800b0e321c846908cbc801700ac01881e5000e19645ff8137147a03240058e630b9a1c22018c02b006217343904031848200ac01887210b02134426e805712d100c60038aa71d322a842058c37154500ae033802b01921c32016c27301e620a2015c1370272003603387008017002c012870480170184003c00d0e4201a474b800b094a15fc28f84d109ba00ac1b1858106b60b345cc85170842110434c8223005a30ec00385271d3a02d41b0851117ee00c401d87c30436046c21e8470807700ec075403183ea064c247402d8056002c0348e97094a160403f81c109a2144426e857f0d320d6c5cc851f0a4e399c1668517084211045fb8e1f046500ae01581c1005600340058e9d0b5201a4268851118761374031819d006205d409d802d086900c62478d3d060610d408a80c4805700340058069009e1c82006c4e100d20262003c419001601a46e9899b1bde001c28f8b7e8017002c1e680250e4a1c04039809f0dd9002e38c8069001613440068bf31d0e0c9c219842d0ada23fc0738030801b002c288806909a21c9404080711cc61c3c0068d5f06c600ac0258bf5130e24241928ac2809701a421084d10a2200ac74b892102362f7c5a88934805701a4087832b124100361fa80810e1e01a42688071001a10d44c9802d09c5003628884d100d2042408a80871241002e392800b00561084006402b80d22fcc08486b4801b0204387807100ba01a474b800d0212041408386b5083a227400f82cb19d61f5c6a281e700960c8c051400d81021c3c038806900ee0454006859f09560f945dc889c801b149404383e480171c94038808100d201b40068cff02361c3c586802b086a39444388e11001621e2015c06d02362c340348cff010201546f7800b017624d2006c0710e4a0204036808907ea01a4387808b00e21c94040805d1cc601b404483f5011a1e1c091827100d23a5c00640238056008c1b4408d8e1e03b40468787024609c438481cb11950236034808b886a39444cd8be3021e2272044c0691cc6243a036c0691d2e2d4403880810e1e01b47168077015e045c0438bdf1269021e154889c80db038c0d6405d810201a474b80711cc61bac03680870a2209c438e86e9086e132c02e408780d23a5c379408180d22d841388e9700e202a4731800d041d01de2d18e8b0b4901ce0348e9680e32bdc034c069001e1c92034c5d300d21c82036c71d0f520032034c06909aa0dd2034c28100d2174c390406984fe09c42d886e30c4601a471d86e880d309040dc82d8801b1c74229853f08f216c466e8b5f0ae61e9c37186df037a06ec120869d16161ba4225800d0c2e069c0a7814304a9019e731802480c30324399405b975a16aa027c56d11aa134404640478baa003c2ed4027803200fa009c0bd017e009c009801102da021201fc03f009e011c00785d51cc60a22023cb7d008d013e01f8c3b008f38dc144403f87ea161436884ab096200fc4ba402180e2000a007c021001e1c0201ac567062e01ca007c5cf001e00d43bd853d0ba238fc37e40358b9e102439181cd047614f413a83850ac22d6c31586410d8200d414b82991bbe06240338b2680831c8c13a8700801f008438085d10b9e011c3e6800f0706083413a8041099a1c3c72f81290e31010600780410d5d011e03085cf008e33a43b14047801e07fc00c837104ce1c62020c0ed01e603dc38c400f801e00842e885cf008e013c02d80410ec6018629e8e3e8083014c34f8d79025e18dc31c86a3085e1a2c33f86d9069232cc2748765021a1264251804080b7102402d876f021a1f4c0e585410faa155412e405b8f5a016c727876080b7016c26685550a7a09d4097806104b218d435186290d0a1b643bb85950ec2072c120849503e20dcc043863d07e1018629e80ed0ec2090431380a11279016e62f8760809f17440278720808703cc13a83d50d9a35dc24d8042809f07fc1b88047001e173c02787af0372069413381af0e3218840688e2b0d421c3c21c865f02d61f2a027c05304ea131409681b90c821ac46fb404780421c02007c0210e020fdc2dc83f90b7a108c20f841b0ad200842e885cf0b06003c02780470506068c02d821f03f20e5a02dc11b161a22b417182bb091625944ad82951299013e2b4858301da07cc17787190f5e326c3b1855504e6096c18784a2801f0fdc00780f30e31011e7148076801f09d41fb8409008e0184007805b0d99003e1fb800f0a7a) (ReplayFast.packedGroup 6 0x1c9400080070f021c82003c001000e1024270800f07da14f46fe85b100a6154437186df0d0a188c32e85df048a35dc24d81af187a314c0db806b002d003e00082c2800f1c6c00287190002018436f85b10e4900160008005000e011c00780110e36033c3804011800a000438d813700c21a4420a8001000a018436080150c8a183c09b83370e1e134c29e8010801f1c6c09b8005000200543228e170e41001e0028007004a1c840658700800f001461d8859000e1c040218716800f012414286f9000e30ec26e800f0e2e02cc019871f00ba004c031401785ca2eba00ac6810db2085a008c34909ba0a6435d82350df2245c058812a801b00042668c510d9a2bf42d740058e32000e00680050006000409b801106ee0fec00c8c1d002a1bfc1f78c750db219140f58298802b00540168484802b0c6c3754011800a1c040018011026e000419b870f081204cc39080df197a070c60f829d0b7a260a008c003026e0014000870100223064076863080231c0438783ef00561a4411e400d800a000c00086f90022005409b801b002e05746828a1f145229147468531001a16dc0d183e6803700c40018137002a0014000800d050e287200ac005050e1be40018011000a36e464183d1002d004637c8005000600041fd801b001a00442de8015026e320c4e980b30e0609dc377401b803a068c00d806503ca1be400280030002008405989d30226042408a8991136a275c4858847014e1c0407883ef18f20132010c3fb000a005c001401d80360fec37c8005000610242de8c35002e1be465e87de8037068c1fd86f90006160c00d85bf084e16f41fd8137137e02cc38b401b8006006c2da8bee8037068c1fd8583084e0fec37c8005000604dc4dc80b3002f03043814015826e2872002ce390dda03f40028285006d00162a280fd0006000437c86d50c86190431685df18e22e7c2c98af9000a137411c8e7d0e2100162ac8e5f0041000e001801d0e35000e38d8e2b07ee003c0638067002a305c5be8bf905be026439f880f0e5900060118719000a000400d80030e4a30ec0124003800a000400d8279002e000c37b8b77004a003c02482850dd6137426981b102821be2001c01b03a600040118003009200ec20389748007006c00280170002008c138853d00060a14392400383a61be411d8029080e386404e803901660edc3678003085d00a60e9800f007a011200bc00100361cc402a800f00920a1402e803e800b0014076830f002e16ac37186e10dbe0f0432e862d16de16341eb83710a36216400d806d0b0e1fe40fe856b02b61be438f821106a211841a34017861e144c312400580da006c2d48c5b003609c40ec826d00da068400d827103b200f42d480230346104c42c84070b621544371836b0b1e0e42001c00500690006000870f0046000c00b871b0d261c9200bc73700be1cca001c001004609e4001801700a2015c02740178e36000c00d800700461c641f7801b0ff20dc4583867f0dae3102001c70f0003006c0368017000200d400140178046011c020801b00da074c0d180230b0e09c42cd8383005208342b781fd082605bc627837906f6053407c8017027e05540a2871d02ce297c226847d08ea059430d864b03c62b7c0c28af0805309c462d809d005229040348dcb00b1014602883ed07de1d9a036c2790dd9008e011801a80d3241c5204067801e0482030cb6f0bbe085a024c00f0b8e01245a98bf91902255a001c1c100fa000a012c025001e01843e283f90dfa08ec554867b131101860078061050a076401d897680c3018437e87ad00661f22030c007001e137c637801300ba0184010405d801e137c6378007003a160c0d1827b0ff23794344808501222fc40eb40078ace15a4003800f00ba16fc0338431187210cc193826080cf001c02e85bf001e0d72031c24b07362742030c24b0dfa0ed40bc405d800e14b401d8049801e25da003c71b009201741dc800680bb017457785bf159d01762da85b7159901262b381c2800f001c02485670e5101262b385650ad2003c01fc6fb04761bec39581630092296c0b989688077307c5fc826e800f159c01d803f0ace001c29e8569028e147c02a8bd30c8619042ef8593123213040e486ee80ab09e4377403f8ad21be2003c5690aca159c37d827b03aa04dc204805d007e08ec0b180551b5a30d4618800714b1017618d87110002008601a802080af31043c586d680ab281c2db8a0a80a7154439d403382c600ca00fc041003d00b60168026800f001c74d4051800e1d42027c0070de1011e0038cd68083001c2eb403f800e1f4201dc0070f5d00de57c81df012a2db41374035800e011a013c0070e4500960078050804709c4612401d801e03f4090401b800e0102008c0070035002e2d4800b000e0fd45a180ed007e0c5c1bb856f19f20eac1d780b1002205a417c802303b6011c2184011885e04bc09385b080170fd41bf80111c6e009c67c8e13001610a40068be31c1a3244145803a801b001c141400b800e009c71b801a800f003400387210016110c376400d80161bb4717801d0e1e00d438c802501861c02003c0530e2e001c38d800d04a6013c392858118c619fc01b8e2f0e1e01d45ea837103f900860e0802080a7002c0f6870f003a0ee40a8804f806a1c62025cb130b5500ee3cf8a8f0106)) (q (ReplayFast.packedGroup 3 0x6ba001c0050b0a000400780030012004c14c40099bfa001a001c007000a0ddc38b85af0dc219a400080090e36156c1b886e70c8a0e2c14c86e5078a012c001801f0082070c65e800d16ea332420b8389022a0b9442b80928013001c00283cd00021024005801506e21c5c2d7853d0f022bfc12086df0e421bb458585df1c7235dc58287010b2a004424d84990e1e0fc407780f104aa073c646868300120ad416782a4802b003c00380050b0a000457f801382b6090417786ec802327ac380400f800e0014000852b0a9e003c58b85ab0dbe177c0008b050e1d003e07680fd16121c02003c00500061c92002c719000a) (q (ReplayFast.packedGroup 1 0x4d41e680010e2e156c2d7805b0dc21b7c34285df0a7a15dc2ba8563160a0624017868707e10026003800300020a542d886e30dbe188c2ef8d770936) (ReplayFast.packedGroup 0 0x9c0048005000e000c09b871b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18682 : (runProg 6 (evenMask 217) (s18682,get4 s18682 0) p18682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4149 u22 22) u42 42) u86 86) u106 106)
  have u66 := (R (R (R (R Z4150 u22 22) u42 42) u86 86) u106 106)
  have u3 := (R (R (R (R Z4151 u22 22) u42 42) u86 86) u106 106)
  have u67 := (R (R (R (R Z4152 u22 22) u42 42) u86 86) u106 106)
  have u23 := (R (R (R (R (R Z5063 u22 22) u42 42) u86 86) u87 87) u106 106)
  have u39 := (R (R (R (R (R Z5138 u22 22) u42 42) u86 86) u103 103) u106 106)
  have u60 := (R (R (R (R (R Z5154 u22 22) u42 42) u86 86) u106 106) u124 124)
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have good : Claims4 f s18682 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6050 u7 7),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1335,(R Z7387 u64 64),Z1335,Z1335⟩,(R Z2450 u79 79),Z3417⟩,⟨⟨Z387,(R Z6386 u110 110),Z387,Z387⟩,⟨(R u78 Z1545 78),(R Z7679 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2698,Z3741⟩,⟨⟨Z645,(R Z6710 u64 64),Z645,Z645⟩,(R u68 Z1859 68),Z2907,(R (R (R (R Z5105 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u4 Z982 4),(R (R Z7028 u7 7) u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2131 u106 106),(R u121 (R u117 Z3136 117) 121),(R (R Z5542 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6122,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1375,(R Z7452 u64 64),Z1375,Z1375⟩,Z2489,Z3539⟩,⟨⟨Z440,Z6474,Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z7722 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z3787⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6871 u47 47),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1937,(R u121 Z2931 121),(R (R (R (R Z5153 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨Z1023,Z7110,Z1023,Z1023⟩,Z2226,Z3206,Z5693⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z6218 u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z7485 u64 64) u110 110),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u121 (R u117 Z2550 117) 121),Z3615⟩,⟨⟨Z546,(R Z6566 u64 64),Z546,Z546⟩,⟨Z1750,(R (R Z7773 u31 31) u47 47),Z1750,Z1750⟩,Z2753,Z3859⟩,⟨⟨(R u1 Z814 1),(R Z6926 u7 7),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1976 u110 110),(R u60 (R u57 Z2950 57) 60),(R (R Z5188 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z7204,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,(R (R Z2289 u106 106) u124 124),Z3257,(R (R Z5772 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6318,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1476,(R Z7634 u31 31),Z1476,Z1476⟩,Z2623,Z3690⟩,⟨⟨(R u68 Z586 68),Z6646,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,(R Z7834 u47 47),Z1818,Z1818⟩,Z2859,Z3883⟩,⟨⟨Z917,(R (R Z6979 u7 7) u47 47),Z917,Z917⟩,Z2073,(R u57 Z3014 57),(R (R Z5378 u42 42) u106 106)⟩,⟨⟨(R u121 Z1280 121),(R Z7286 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2344 u110 110),Z3337,Z5958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z6070 u7 7),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1339,(R Z7420 u47 47),Z1339,Z1339⟩,Z2454,Z3430⟩,⟨⟨(R u1 Z398 1),Z6406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z7684 u64 64) u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2713 u124 124),Z3746⟩,⟨⟨(R u78 Z681 78),(R (R Z6730 u7 7) u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u68 Z1864 68),Z2911,(R (R Z5111 u22 22) u86 86)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z7035 u7 7) u47 47) u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2210 u47 47),Z3158,(R (R Z5547 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6146,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1381,(R (R Z7458 u31 31) u47 47),Z1381,Z1381⟩,Z2499,Z3566⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R Z6492 u64 64),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u65 Z1692 65),(R (R Z7731 u47 47) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2739 117),Z3806⟩,⟨⟨(R (R (R u15 (R Z729 u7 7) 15) u31 31) u47 47),(R (R Z6880 u64 64) u110 110),(R (R (R u15 (R Z729 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z729 u7 7) 15) u31 31) u47 47)⟩,Z1951,(R u121 Z2936 121),(R (R Z5158 u22 22) u86 86)⟩,⟨⟨(R u117 Z1067 117),Z7123,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2234,Z3211,(R (R Z5755 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),Z6246,(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z249 u2 2) u14 14) u22 22)⟩,⟨Z1423,(R Z7503 u31 31),Z1423,Z1423⟩,Z2581,Z3623⟩,⟨⟨(R u4 Z555 4),(R (R Z6590 u31 31) u47 47),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7784 u31 31) u47 47),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 Z2758 53),Z3866⟩,⟨⟨(R u65 Z849 65),(R (R Z6931 u7 7) u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,(R u121 Z2977 121),Z5325⟩,⟨⟨(R u57 Z1239 57),(R Z7237 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2293 u124 124),Z3261,(R (R Z5779 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z6334 u110 110),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1496,(R Z7649 u47 47),Z1496,Z1496⟩,Z2646,Z3719⟩,⟨⟨(R u68 Z592 68),(R Z6662 u47 47),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1828 4),(R (R Z7841 u47 47) u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z2883 u55 55) u64 64),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨Z952,(R (R Z6991 u7 7) u64 64),Z952,Z952⟩,(R Z2079 u103 103),(R u121 Z3038 121),Z5395⟩,⟨⟨Z1300,(R Z7331 u64 64),Z1300,Z1300⟩,Z2350,Z3352,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6086 u7 7) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u31 31),(R Z7431 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2472,Z3489⟩,⟨⟨(R u65 Z421 65),(R Z6434 u110 110),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1618 32),Z7691,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R Z2717 u124 124),Z3759⟩,⟨⟨(R u78 Z689 78),(R Z6828 u64 64),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u117 Z1903 117),(R u57 Z2920 57),(R (R Z5129 u22 22) u86 86)⟩,⟨⟨(R u68 Z1004 68),(R Z7044 u31 31),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2217,(R Z3179 u64 64),(R (R Z5663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6166 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1390,(R Z7467 u64 64),Z1390,Z1390⟩,(R Z2503 u110 110),Z3589⟩,⟨⟨Z493,Z6514,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z7753 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2744 117),Z3827⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6909 u7 7),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z1963,(R u121 Z2940 121),(R (R Z5164 u22 22) u86 86)⟩,⟨⟨(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R Z7157 u64 64),(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55)⟩,Z2239,(R (R (R (R Z3235 u31 31) u47 47) u55 55) u64 64),(R (R Z5761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6270,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7525,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2600,Z3641⟩,⟨⟨(R u4 Z563 4),(R Z6614 u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u39 Z1782 39),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u117 Z2781 117),Z3875⟩,⟨⟨(R Z888 u2 2),(R Z6940 u7 7),(R Z888 u2 2),(R Z888 u2 2)⟩,(R u39 Z2040 39),(R u60 (R u57 Z3000 57) 60),Z5355⟩,⟨⟨(R u121 Z1265 121),(R Z7247 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2318 u47 47),Z3298,Z5809⟩⟩,⟨⟨⟨(R u68 Z366 68),Z6350,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1500,(R (R Z7657 u31 31) u47 47),Z1500,Z1500⟩,Z2665,Z3726⟩,⟨⟨(R u15 Z613 15),(R Z6678 u47 47),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u4 Z1836 4),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2897,(R (R Z5081 u22 22) u86 86)⟩,⟨⟨(R Z967 u67 67),(R (R Z7003 u7 7) u31 31),(R Z967 u67 67),(R Z967 u67 67)⟩,Z2083,(R u60 Z3072 60),(R (R Z5444 u42 42) u106 106)⟩,⟨⟨Z1311,(R Z7350 u47 47),Z1311,Z1311⟩,(R (R Z2370 u14 14) u42 42),Z3359,(R Z6018 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z6098 u7 7) u64 64),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1370,(R Z7441 u47 47),Z1370,Z1370⟩,Z2485,Z3505⟩,⟨⟨(R u65 Z428 65),Z6454,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z7700 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u53 Z2724 53),Z3776⟩,⟨⟨(R u78 Z699 78),(R Z6862 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u117 Z1917 117),(R u57 Z2927 57),(R (R (R (R Z5149 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1012 68),(R Z7079 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2222,Z3183,(R (R Z5667 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u60 Z1398 60),(R Z7478 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u57 (R u53 Z2518 53) 57),Z3595⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6538,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1735 u2 2),(R (R Z7763 u47 47) u110 110),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2749 117),Z3831⟩,⟨⟨(R u78 Z797 78),(R (R Z6916 u7 7) u64 64),(R u78 Z797 78),(R u78 Z797 78)⟩,(R Z1972 u110 110),(R u121 Z2945 121),(R (R Z5174 u22 22) u86 86)⟩,⟨⟨(R u32 (R u23 Z1191 23) 32),(R Z7193 u31 31),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,(R u60 Z2248 60),Z3245,(R (R Z5766 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z6298,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨(R Z1471 u31 31),Z7583,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2608,Z3675⟩,⟨⟨(R u68 Z577 68),Z6630,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7807 u64 64),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u117 Z2787 117),Z3879⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z6970 u7 7) u64 64),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2068,(R u57 Z3010 57),(R (R Z5374 u42 42) u106 106)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7262 u31 31) u47 47),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2334,(R (R Z3315 u96 96) u124 124),Z5839⟩⟩,⟨⟨⟨(R u68 Z373 68),Z6370,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1513 32),(R Z7666 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u60 Z2677 60),Z3733⟩,⟨⟨(R u78 Z633 78),(R Z6694 u110 110),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1851 68),Z2903,(R (R (R (R Z5092 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u4 Z973 4),(R (R Z7015 u7 7) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2123 121),(R u57 (R u53 Z3110 53) 57),(R (R Z5468 u42 42) u106 106)⟩,⟨⟨Z1326,(R (R Z7366 u31 31) u110 110),Z1326,Z1326⟩,Z2433,Z3378,(R Z6034 u7 7)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6054 u7 7),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1336,(R (R Z7396 u47 47) u64 64),Z1336,Z1336⟩,(R (R Z2451 u79 79) u103 103),Z3420⟩,⟨⟨(R u1 Z389 1),Z6394,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7681 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2699,Z3742⟩,⟨⟨(R Z651 u79 79),(R Z6716 u7 7),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1860 68),Z2908,(R (R Z5106 u22 22) u86 86)⟩,⟨⟨(R u4 Z984 4),(R (R Z7030 u7 7) u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2189,(R u121 (R u117 Z3142 117) 121),(R (R Z5543 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6126,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1377,(R Z7455 u31 31),Z1377,Z1377⟩,Z2490,Z3540⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6478 u110 110),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u1 Z1668 1),(R Z7726 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R u53 Z2736 53) u55 55),Z3789⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6873 u64 64),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1939,(R u121 Z2932 121),(R (R (R (R Z5155 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),(R Z7117 u64 64),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,Z2228,(R Z3207 u110 110),Z5694⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6222 u47 47),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z7486 u47 47),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u121 (R u117 Z2551 117) 121),Z3616⟩,⟨⟨(R u4 Z548 4),(R Z6568 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7775 u31 31) u64 64),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2754 53),Z3860⟩,⟨⟨(R u1 Z819 1),(R (R Z6928 u7 7) u110 110),(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R u39 (R Z2000 u7 7) 39) u55 55),(R u57 Z2951 57),(R (R Z5189 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z7205,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,(R Z2290 u106 106),Z3258,(R (R Z5774 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6322,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,(R Z7640 u47 47),Z1485,Z1485⟩,(R Z2634 u55 55),Z3691⟩,⟨⟨(R u68 Z587 68),(R Z6650 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),(R Z7836 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2878,Z3884⟩,⟨⟨(R u23 Z935 23),(R (R Z6981 u7 7) u64 64),(R u23 Z935 23),(R u23 Z935 23)⟩,Z2076,(R u57 Z3015 57),(R (R Z5380 u42 42) u106 106)⟩,⟨⟨Z1282,(R (R Z7291 u47 47) u64 64),Z1282,Z1282⟩,(R Z2345 u110 110),Z3339,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6074 u7 7),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1340,(R Z7422 u64 64),Z1340,Z1340⟩,Z2465,Z3462⟩,⟨⟨(R u1 Z405 1),Z6418,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z7686 u47 47) u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R Z2714 u124 124),Z3749⟩,⟨⟨(R u78 Z683 78),(R Z6755 u31 31),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u53 (R u39 Z1874 39) 53),(R u57 Z2914 57),(R (R Z5113 u22 22) u86 86)⟩,⟨⟨(R u4 Z990 4),(R (R Z7036 u7 7) u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2212 u47 47),Z3175,(R (R Z5549 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6150,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1384,(R (R Z7460 u31 31) u64 64),Z1384,Z1384⟩,Z2500,Z3574⟩,⟨⟨(R u78 Z472 78),Z6494,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1694 65),(R (R Z7738 u31 31) u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2740 117),Z3809⟩,⟨⟨(R (R (R u15 (R Z730 u7 7) 15) u31 31) u47 47),(R Z6883 u64 64),(R (R (R u15 (R Z730 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z730 u7 7) 15) u31 31) u47 47)⟩,Z1954,(R u121 Z2937 121),(R (R Z5160 u22 22) u86 86)⟩,⟨⟨(R u117 Z1069 117),Z7129,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2236,(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R Z5756 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6250,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7508 u110 110),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2582,Z3633⟩,⟨⟨(R u4 Z557 4),Z6602,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7787 u31 31) u110 110),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u53 Z2759 53),Z3868⟩,⟨⟨Z859,(R Z6934 u7 7),Z859,Z859⟩,(R u39 Z2032 39),(R u121 Z2979 121),(R (R Z5330 u42 42) u106 106)⟩,⟨⟨(R u57 Z1242 57),Z7238,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2294 u106 106) u124 124),Z3263,(R (R Z5781 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z6338 u47 47),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1497,(R Z7651 u64 64),Z1497,Z1497⟩,Z2660,Z3721⟩,⟨⟨Z595,Z6666,Z595,Z595⟩,⟨(R u4 Z1831 4),(R (R Z7843 u47 47) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2885 u64 64),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨Z958,(R (R Z6992 u7 7) u31 31),Z958,Z958⟩,(R Z2080 u103 103),(R u121 Z3039 121),Z5399⟩,⟨⟨Z1302,(R Z7334 u31 31),Z1302,Z1302⟩,Z2351,Z3353,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6089 u7 7) u47 47),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u31 31),(R Z7433 u64 64),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R (R Z2477 u47 47) u64 64),Z3491⟩,⟨⟨(R u65 Z422 65),Z6442,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1620 32),(R Z7694 u47 47),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R Z2718 u124 124),Z3762⟩,⟨⟨(R u78 Z690 78),(R Z6838 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u117 Z1905 117),(R u57 Z2921 57),(R (R Z5131 u22 22) u86 86)⟩,⟨⟨(R u68 Z1006 68),Z7048,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2219,(R Z3180 u64 64),(R (R Z5664 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6174,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1391,(R Z7473 u64 64),Z1391,Z1391⟩,(R Z2504 u110 110),Z3591⟩,⟨⟨(R u15 Z512 15),(R Z6518 u110 110),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1706,(R Z7758 u64 64),Z1706,Z1706⟩,(R u117 Z2745 117),Z3828⟩,⟨⟨(R u15 Z765 15),(R Z6911 u7 7),(R u15 Z765 15),(R u15 Z765 15)⟩,Z1966,(R u121 Z2942 121),(R (R Z5165 u22 22) u86 86)⟩,⟨⟨(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R (R Z7169 u64 64) u110 110),(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55)⟩,Z2240,(R (R (R Z3237 u31 31) u47 47) u55 55),(R (R Z5762 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z6278 u110 110),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1447,(R Z7530 u64 64),Z1447,Z1447⟩,Z2601,Z3642⟩,⟨⟨(R u4 Z564 4),(R Z6618 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1789 u3 3),(R (R Z7794 u31 31) u47 47),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2782 117),Z3876⟩,⟨⟨Z892,(R (R Z6942 u7 7) u110 110),Z892,Z892⟩,Z2044,(R u60 (R u57 Z3001 57) 60),Z5356⟩,⟨⟨(R u121 Z1268 121),(R Z7248 u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2319 u47 47),Z3304,Z5812⟩⟩,⟨⟨⟨(R u68 Z367 68),Z6354,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1501 32),(R Z7658 u31 31),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2666,Z3727⟩,⟨⟨(R u15 Z615 15),Z6682,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1837 4),(R (R Z7852 u47 47) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2899,(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z7004 u7 7) u31 31),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u57 Z2095 57),(R (R u60 Z3073 60) u64 64),(R (R Z5465 u42 42) u106 106)⟩,⟨⟨Z1316,(R Z7361 u64 64),Z1316,Z1316⟩,(R (R Z2374 u14 14) u42 42),Z3373,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6102,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1372,(R Z7443 u64 64),Z1372,Z1372⟩,Z2486,Z3506⟩,⟨⟨(R u65 Z430 65),Z6462,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z7702 u31 31) u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u53 Z2725 53),Z3778⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6863,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R Z1919 u103 103),(R u57 Z2928 57),(R (R (R (R Z5150 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1013 68),Z7084,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2223,Z3197,(R (R Z5668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6194,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z7480 u47 47),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u57 (R u53 Z2524 53) 57),Z3596⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6550,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z7765 u64 64) u110 110),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u117 Z2750 117),Z3833⟩,⟨⟨(R u78 Z799 78),(R Z6920 u7 7),(R u78 Z799 78),(R u78 Z799 78)⟩,Z1973,Z2946,(R (R Z5176 u22 22) u86 86)⟩,⟨⟨(R u32 Z1200 32),Z7197,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u60 Z2261 60),Z3246,(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103),Z6302,(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103),(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103)⟩,⟨Z1472,(R Z7587 u64 64),Z1472,Z1472⟩,Z2610,Z3680⟩,⟨⟨(R u68 Z580 68),Z6634,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1815 u67 67),(R (R Z7812 u47 47) u110 110),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2833 117),Z3880⟩,⟨⟨(R Z914 u66 66),(R (R Z6973 u7 7) u31 31),(R Z914 u66 66),(R Z914 u66 66)⟩,Z2070,(R u57 Z3011 57),(R (R Z5375 u42 42) u106 106)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7264 u31 31) u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,(R (R Z3316 u96 96) u124 124),Z5843⟩⟩,⟨⟨⟨(R u68 Z377 68),Z6374,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u78 Z1532 78),(R Z7672 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2679,Z3735⟩,⟨⟨(R u78 Z634 78),(R (R Z6698 u64 64) u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u68 Z1853 68),Z2904,(R (R Z5093 u22 22) u86 86)⟩,⟨⟨(R u4 Z976 4),(R (R Z7019 u7 7) u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 Z2125 121),(R u57 (R u53 Z3116 53) 57),(R (R Z5471 u42 42) u106 106)⟩,⟨⟨Z1328,(R (R Z7367 u31 31) u47 47),Z1328,Z1328⟩,Z2439,Z3380,(R Z6038 u7 7)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6058 u7 7),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1337,(R Z7397 u64 64),Z1337,Z1337⟩,(R (R Z2452 u79 79) u103 103),Z3422⟩,⟨⟨(R u1 Z392 1),(R Z6398 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1592,(R (R Z7682 u47 47) u110 110),Z1592,Z1592⟩,Z2704,Z3743⟩,⟨⟨(R u78 Z679 78),(R Z6719 u7 7),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u68 Z1862 68),Z2909,(R (R Z5107 u22 22) u86 86)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z7031 u7 7) u47 47) u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2193,(R u121 (R u117 Z3148 117) 121),(R (R Z5544 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6130,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1378,(R Z7456 u31 31),Z1378,Z1378⟩,Z2497,Z3543⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z6486,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1680,(R (R Z7727 u47 47) u110 110),Z1680,Z1680⟩,(R u117 Z2737 117),Z3791⟩,⟨⟨(R u15 Z706 15),(R Z6877 u64 64),(R u15 Z706 15),(R u15 Z706 15)⟩,Z1942,(R u121 Z2933 121),(R (R (R (R Z5156 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z7120,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,Z2232,(R Z3208 u110 110),Z5698⟩⟩,⟨⟨⟨Z225,Z6226,Z225,Z225⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z7487 u47 47) u64 64),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,Z2560,Z3619⟩,⟨⟨(R u4 Z551 4),(R Z6570 u31 31),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1761 u66 66),(R Z7782 u31 31),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2755 53),Z3861⟩,⟨⟨(R u65 Z840 65),(R (R Z6929 u7 7) u47 47),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R u39 (R Z2001 u7 7) 39) u47 47) u55 55),(R u57 Z2953 57),(R (R Z5317 u42 42) u106 106)⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R Z7226 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R (R Z2291 u106 106) u124 124),Z3259,(R (R Z5775 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6326,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1487,(R Z7642 u64 64),Z1487,Z1487⟩,(R Z2635 u55 55),Z3692⟩,⟨⟨(R u68 Z589 68),Z6654,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R (R Z7837 u47 47) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z2880 u55 55) u64 64),Z3885⟩,⟨⟨(R Z941 u3 3),(R (R Z6983 u7 7) u31 31),(R Z941 u3 3),(R Z941 u3 3)⟩,(R Z2077 u103 103),(R u121 Z3036 121),Z5388⟩,⟨⟨Z1288,(R Z7292 u64 64),Z1288,Z1288⟩,(R Z2346 u110 110),Z3341,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6078 u7 7),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z7423,Z1341,Z1341⟩,Z2467,Z3465⟩,⟨⟨(R u65 Z415 65),Z6426,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z7687 u64 64),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2715,Z3756⟩,⟨⟨(R u78 Z684 78),(R Z6790 u47 47),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u53 Z1879 53),(R u57 Z2917 57),(R (R Z5114 u22 22) u86 86)⟩,⟨⟨(R u68 Z999 68),Z7038,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2215 u47 47),Z3177,Z5557⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6154 u110 110),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1387,Z7462,Z1387,Z1387⟩,(R Z2501 u110 110),Z3575⟩,⟨⟨(R u78 Z478 78),Z6502,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1698 65),(R (R Z7740 u31 31) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2741 117),Z3823⟩,⟨⟨(R (R (R u15 (R Z731 u7 7) 15) u31 31) u47 47),(R (R Z6892 u7 7) u31 31),(R (R (R u15 (R Z731 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z731 u7 7) 15) u31 31) u47 47)⟩,Z1957,(R u121 Z2938 121),(R (R Z5161 u22 22) u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z7131,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2237,(R (R (R Z3233 u31 31) u55 55) u64 64),(R (R Z5757 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z253 u2 2) u14 14) u22 22),Z6254,(R (R (R Z253 u2 2) u14 14) u22 22),(R (R (R Z253 u2 2) u14 14) u22 22)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7511 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2585,Z3635⟩,⟨⟨(R u4 Z560 4),Z6606,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1765,(R (R Z7788 u31 31) u47 47),Z1765,Z1765⟩,(R u53 Z2761 53),Z3873⟩,⟨⟨Z864,(R (R Z6937 u7 7) u31 31),Z864,Z864⟩,(R u39 Z2033 39),(R u121 Z2981 121),Z5334⟩,⟨⟨(R u57 Z1248 57),(R Z7239 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3292,(R (R Z5784 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6342,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1498,(R Z7654 u31 31),Z1498,Z1498⟩,Z2661,Z3722⟩,⟨⟨Z599,(R Z6670 u64 64),Z599,Z599⟩,⟨(R u4 Z1833 4),(R (R Z7845 u64 64) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2893,(R (R (R (R Z5078 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z6998 u7 7) u47 47),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R Z2081 u103 103),(R u121 Z3040 121),Z5406⟩,⟨⟨Z1305,(R Z7342 u64 64),Z1305,Z1305⟩,Z2356,Z3355,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6090 u7 7) u47 47),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1367 u31 31),(R Z7435 u31 31),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R (R Z2478 u47 47) u64 64),Z3493⟩,⟨⟨(R u65 Z424 65),(R Z6446 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1623 32),(R Z7696 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2722 53),Z3763⟩,⟨⟨(R u78 Z692 78),(R Z6847 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u117 Z1907 117),(R u57 Z2922 57),(R (R Z5134 u22 22) u86 86)⟩,⟨⟨(R u68 Z1008 68),Z7071,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2220,(R Z3181 u64 64),(R (R Z5665 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6178,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1394,Z7474,Z1394,Z1394⟩,(R Z2506 u110 110),Z3593⟩,⟨⟨(R Z517 u3 3),Z6526,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1712,(R Z7760 u47 47),Z1712,Z1712⟩,(R u117 Z2747 117),Z3829⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z6913 u7 7) u110 110),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z1969,(R u121 Z2943 121),(R (R Z5168 u22 22) u86 86)⟩,⟨⟨Z1182,(R Z7179 u31 31),Z1182,Z1182⟩,Z2241,Z3243,(R (R Z5763 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z6286,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R Z1469 u31 31),(R (R Z7536 u31 31) u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2602,Z3649⟩,⟨⟨(R u4 Z566 4),Z6622,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1799,(R (R (R Z7795 u31 31) u47 47) u64 64),Z1799,Z1799⟩,(R u117 Z2784 117),Z3877⟩,⟨⟨Z899,(R (R Z6943 u7 7) u47 47),Z899,Z899⟩,Z2046,(R u60 (R u57 Z3002 57) 60),Z5361⟩,⟨⟨(R u121 Z1270 121),(R Z7256 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2320,(R (R Z3312 u96 96) u124 124),Z5833⟩⟩,⟨⟨⟨(R u68 Z371 68),Z6358,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1504 32),(R (R Z7659 u31 31) u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u60 Z2668 60),Z3729⟩,⟨⟨(R u78 Z631 78),(R Z6686 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1838 4),Z2901,(R (R Z5086 u22 22) u86 86)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z7006 u7 7) u31 31) u47 47),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u57 Z2102 57),(R (R u60 Z3074 60) u64 64),(R (R Z5466 u42 42) u106 106)⟩,⟨⟨Z1317,(R Z7364 u31 31),Z1317,Z1317⟩,Z2428,Z3375,(R Z6026 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6110,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1373,(R Z7444 u31 31),Z1373,Z1373⟩,Z2487,Z3536⟩,⟨⟨(R u65 Z431 65),Z6466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z7704 u31 31) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u53 Z2731 53),Z3780⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6864,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,Z1924,(R u57 Z2929 57),(R (R (R (R Z5151 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1015 68),Z7089,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2224,Z3199,(R (R Z5670 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6202,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u60 Z1404 60),(R Z7482 u64 64),(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R u121 (R u117 Z2538 117) 121),Z3613⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z6554 u110 110),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1738 u2 2) u42 42),(R (R Z7767 u47 47) u64 64),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u117 Z2751 117),Z3837⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z6923 u7 7) u31 31),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R Z1974 u110 110),(R u60 (R u57 Z2947 57) 60),(R (R Z5179 u22 22) u86 86)⟩,⟨⟨(R u32 Z1202 32),(R Z7199 u47 47),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R Z2264 u42 42),Z3247,(R (R Z5769 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103),Z6306,(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103),(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103)⟩,⟨(R Z1473 u31 31),(R Z7596 u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2611,Z3684⟩,⟨⟨(R u68 Z581 68),(R Z6638 u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z7814 u64 64) u110 110),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u117 Z2834 117),Z3881⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R Z6976 u7 7),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,Z2071,(R u57 Z3012 57),(R (R Z5376 u42 42) u106 106)⟩,⟨⟨(R u121 Z1277 121),(R Z7280 u47 47),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2339,Z3317,Z5855⟩⟩,⟨⟨⟨(R u68 Z378 68),Z6378,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1533,(R Z7675 u47 47),Z1533,Z1533⟩,(R u60 Z2681 60),Z3737⟩,⟨⟨(R u78 Z635 78),(R Z6702 u47 47),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1854 68),Z2905,(R (R Z5098 u22 22) u86 86)⟩,⟨⟨(R u4 Z978 4),(R (R Z7024 u7 7) u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 Z2126 121),(R u57 (R u53 Z3122 53) 57),Z5494⟩,⟨⟨Z1329,(R (R Z7369 u31 31) u64 64),Z1329,Z1329⟩,(R Z2448 u103 103),Z3412,(R Z6042 u7 7)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6062 u7 7),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1338,(R Z7414 u31 31),Z1338,Z1338⟩,(R (R Z2453 u79 79) u103 103),Z3424⟩,⟨⟨(R u1 Z396 1),Z6402,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7683 u110 110),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2705,Z3745⟩,⟨⟨(R u78 Z680 78),(R Z6725 u7 7),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u68 Z1863 68),Z2910,(R (R Z5108 u22 22) u86 86)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z7033 u7 7) u64 64) u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2198,(R u121 (R u117 Z3149 117) 121),(R (R Z5545 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6138,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1379,(R (R Z7457 u31 31) u110 110),Z1379,Z1379⟩,Z2498,Z3563⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),(R Z6490 u64 64),(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨(R u65 Z1689 65),(R (R Z7729 u64 64) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2738 117),Z3801⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z6878 u47 47) u110 110),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,Z1948,(R u121 Z2934 121),(R (R Z5157 u22 22) u86 86)⟩,⟨⟨(R u53 Z1041 53),Z7122,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2233,(R Z3209 u110 110),(R (R Z5753 u42 42) u106 106)⟩⟩,⟨⟨⟨Z228,Z6234,Z228,Z228⟩,⟨Z1422,(R Z7488 u64 64),Z1422,Z1422⟩,Z2576,Z3620⟩,⟨⟨(R u4 Z554 4),(R Z6582 u31 31),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z7783 u31 31) u110 110),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 Z2756 53),Z3863⟩,⟨⟨(R u65 Z845 65),(R Z6930 u7 7),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R u39 (R Z2003 u7 7) 39) u47 47) u55 55),(R u57 Z2955 57),Z5318⟩,⟨⟨(R (R Z1234 u86 86) u96 96),(R Z7229 u31 31),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,(R (R Z2292 u106 106) u124 124),Z3260,(R (R Z5777 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6330,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1495,(R Z7643 u31 31),Z1495,Z1495⟩,(R Z2639 u55 55),Z3696⟩,⟨⟨(R u68 Z590 68),(R Z6658 u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),(R (R Z7839 u64 64) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z2881 u55 55) u64 64),Z3886⟩,⟨⟨Z947,(R (R Z6989 u7 7) u47 47),Z947,Z947⟩,(R Z2078 u103 103),(R u121 Z3037 121),Z5390⟩,⟨⟨Z1299,(R Z7298 u31 31),Z1299,Z1299⟩,Z2347,Z3351,Z5982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6082 u7 7),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1349,(R Z7425 u31 31),Z1349,Z1349⟩,Z2469,Z3467⟩,⟨⟨(R u65 Z418 65),Z6430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1617 32),(R Z7688 u31 31),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2716 u124 124),Z3758⟩,⟨⟨(R u78 Z686 78),(R Z6792 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u53 (R u39 Z1885 39) 53),(R u57 Z2918 57),(R (R (R (R Z5128 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z7042,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2216,Z3178,Z5564⟩⟩,⟨⟨⟨Z175,Z6162,Z175,Z175⟩,⟨Z1389,Z7463,Z1389,Z1389⟩,(R Z2502 u110 110),Z3577⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6510,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u65 Z1700 65),(R Z7747 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2742 117),Z3826⟩,⟨⟨Z758,(R (R Z6908 u7 7) u31 31),Z758,Z758⟩,Z1962,(R u121 Z2939 121),(R (R Z5163 u22 22) u86 86)⟩,⟨⟨(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R Z7136 u64 64),(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55)⟩,Z2238,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z5759 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),Z6262,(R (R (R Z254 u2 2) u14 14) u22 22),(R (R (R Z254 u2 2) u14 14) u22 22)⟩,⟨(R (R Z1445 u96 96) u124 124),Z7516,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2599,Z3637⟩,⟨⟨(R u4 Z561 4),Z6610,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u39 Z1776 39),(R (R Z7790 u31 31) u64 64),(R u39 Z1776 39),(R u39 Z1776 39)⟩,(R u117 Z2780 117),Z3874⟩,⟨⟨(R (R Z885 u2 2) u22 22),(R Z6938 u7 7),(R (R Z885 u2 2) u22 22),(R (R Z885 u2 2) u22 22)⟩,(R u39 Z2038 39),Z2999,(R (R Z5353 u42 42) u106 106)⟩,⟨⟨(R u57 Z1253 57),(R Z7245 u47 47),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2316 u47 47),Z3293,Z5802⟩⟩,⟨⟨⟨(R u68 Z365 68),(R Z6346 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1499,(R Z7655 u31 31),Z1499,Z1499⟩,Z2663,Z3725⟩,⟨⟨(R u15 Z611 15),(R Z6674 u110 110),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u4 Z1834 4),(R (R Z7847 u47 47) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2895,(R (R Z5079 u22 22) u86 86)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z7000 u7 7) u64 64),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2082,(R u121 Z3041 121),Z5413⟩,⟨⟨Z1310,(R Z7344 u31 31),Z1310,Z1310⟩,Z2362,Z3357,(R Z6014 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6094 u7 7),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1368,Z7439,Z1368,Z1368⟩,(R (R Z2479 u47 47) u64 64),Z3495⟩,⟨⟨(R u65 Z427 65),Z6450,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z7699 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u53 Z2723 53),Z3775⟩,⟨⟨(R u78 Z695 78),(R Z6860 u47 47),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u117 Z1914 117),(R u57 Z2926 57),(R (R (R (R Z5148 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1010 68),Z7077,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2221,(R Z3182 u64 64),(R (R Z5666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6186,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1395 32),(R Z7476 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3594⟩,⟨⟨Z529,(R Z6530 u64 64),Z529,Z529⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z7762 u64 64),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u117 Z2748 117),Z3830⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z6914 u7 7) u47 47),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R Z1971 u110 110),(R u121 Z2944 121),(R (R Z5171 u22 22) u86 86)⟩,⟨⟨(R u32 (R u23 Z1187 23) 32),Z7191,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,Z2242,Z3244,(R (R Z5764 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),Z6294,(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨(R Z1470 u31 31),(R Z7577 u64 64),(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2607,Z3651⟩,⟨⟨(R u68 Z574 68),(R Z6626 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z7805 u47 47),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u117 Z2785 117),Z3878⟩,⟨⟨(R (R Z911 u66 66) u86 86),(R (R Z6945 u7 7) u64 64),(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,Z2056,(R u60 (R u57 Z3003 57) 60),(R (R Z5373 u42 42) u106 106)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7261 u31 31) u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2321 u47 47),(R (R Z3313 u96 96) u124 124),Z5838⟩⟩,⟨⟨⟨(R u68 Z372 68),Z6362,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1507,(R Z7663 u110 110),Z1507,Z1507⟩,(R u60 Z2671 60),Z3732⟩,⟨⟨(R u78 Z632 78),(R (R Z6690 u47 47) u110 110),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u68 Z1848 68),Z2902,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨Z970,(R (R (R Z7008 u7 7) u31 31) u64 64),Z970,Z970⟩,(R u121 Z2121 121),(R (R u60 Z3075 60) u64 64),(R (R Z5467 u42 42) u106 106)⟩,⟨⟨Z1319,(R Z7365 u31 31),Z1319,Z1319⟩,Z2430,Z3376,(R Z6030 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6114,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1374,(R Z7450 u47 47),Z1374,Z1374⟩,Z2488,Z3538⟩,⟨⟨Z436,Z6470,Z436,Z436⟩,⟨Z1659,(R Z7720 u47 47),Z1659,Z1659⟩,(R u53 Z2732 53),Z3784⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6869,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,Z1935,(R u121 Z2930 121),(R (R (R (R Z5152 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R Z7109 u31 31),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2225,(R Z3205 u110 110),Z5675⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6210,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1405 32),(R (R Z7483 u47 47) u110 110),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3614⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6562,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1744,(R Z7768 u64 64),Z1744,Z1744⟩,(R u117 Z2752 117),Z3854⟩,⟨⟨Z811,(R Z6924 u7 7),Z811,Z811⟩,(R Z1975 u110 110),(R u60 (R u57 Z2948 57) 60),(R (R Z5183 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z7201 u64 64),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,Z2275,Z3256,(R (R Z5770 u42 42) u106 106)⟩⟩,⟨⟨⟨Z334,Z6310,Z334,Z334⟩,⟨Z1475,(R (R Z7629 u64 64) u110 110),Z1475,Z1475⟩,Z2613,Z3686⟩,⟨⟨(R u68 Z583 68),(R Z6642 u47 47),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z7829 u64 64) u110 110),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u117 Z2843 117),Z3882⟩,⟨⟨(R (R Z916 u66 66) u86 86),(R (R Z6978 u7 7) u110 110),(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,Z2072,(R u57 Z3013 57),(R (R Z5377 u42 42) u106 106)⟩,⟨⟨(R u121 Z1279 121),(R Z7282 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2342 u110 110),Z3331,(R Z5954 u7 7)⟩⟩,⟨⟨⟨(R u68 Z379 68),Z6382,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1536 78),(R Z7677 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2693,Z3739⟩,⟨⟨Z644,(R (R Z6706 u47 47) u64 64),Z644,Z644⟩,(R u68 Z1857 68),Z2906,(R (R Z5103 u22 22) u86 86)⟩,⟨⟨(R u4 Z980 4),(R (R Z7026 u7 7) u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 Z2128 121),(R u57 (R u53 Z3123 53) 57),(R (R Z5522 u42 42) u106 106)⟩,⟨⟨Z1330,(R Z7385 u47 47),Z1330,Z1330⟩,(R (R Z2449 u79 79) u103 103),Z3413,(R Z6046 u7 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18682 ok18682)
