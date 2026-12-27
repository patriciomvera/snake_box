import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31640 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794030) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 8265060178308352278580) (lf 3288670247) (lf 3288670247)) (node (lf 5302181903) (lf 9372081019704308629600) (lf 5302181903) (lf 5302181903)) (node (lf 974947) (lf 882809990099271694) (lf 974947) (lf 974947))) (node (node (lf 1646737) (lf 1035940073541779532) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 8265123229802647207990) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 1022431474689376278) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 104463671722006) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 1026943869269082208) (lf 14161207443) (lf 14161207443)) (node (lf 1414197357163462698) (lf 981896874993287244) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 53332287299617) (lf 140754334122032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 846777896021721124) (lf 3227943) (lf 3227943))) (node (node (lf 10805747853) (lf 102262634922030) (lf 10805747853) (lf 10805747853)) (node (lf 1035945575462789254) (lf 981902372551442516) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 7969885253729721565240) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204359) (lf 98961684070407) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1135006070466052148) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 1022418279878557708) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 792714904452071444) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 125353251864654) (lf 11476885643) (lf 11476885643)) (node (lf 6936804533563976614036) (lf 918836583800078394) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410684874907) (lf 1044959918455324698) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 103364428529690) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615582834835) (lf 125352379449351) (lf 100615582834835) (lf 100615582834835)) (node (lf 138551150198964) (lf 8486484170782192386124) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 140752723574840) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 1153018272770555942) (lf 3473717) (lf 3473717))) (node (node (lf 221207) (lf 139646433083438) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 1144037459110920276) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1153002877996924942) (lf 1859787) (lf 1859787)) (node (lf 3539301) (lf 140750777450566) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1351813) (lf 981884783385329718) (lf 1351813) (lf 1351813)) (node (lf 1351139265060618252) (lf 9371981916323250487348) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 51132995510293) (lf 124807321600014) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 1153029266679037972) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597698182) (lf 123154362794068) (lf 9597698182) (lf 9597698182)) (node (lf 135802102669479) (lf 1008908577555513402) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839366271999406669900) (lf 1022418281489170468) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 141304291885280) (lf 846777895753285664) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5972893717) (lf 1144040757645852679) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 119852807913550) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1022435875822960708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 1044938479454978096) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 1144034160575987758) (lf 12013887651) (lf 12013887651)) (node (lf 14698504331) (lf 8486529212276024311894) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 1153006176531857422) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 17181425756) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598033) (lf 102262634921989) (lf 598033) (lf 598033)) (node (lf 3691421747) (lf 981884780365332534) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022418280415428628) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 1153009475603660822) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715085) (lf 1008923973201428566) (lf 10805715085) (lf 10805715085)) (node (lf 8120639543) (lf 9371954898024021098554) (lf 8120639543) (lf 8120639543)) (node (lf 745551) (lf 1022435873809694758) (lf 745551) (lf 745551)) (node (lf 3326221) (lf 104464342810656) (lf 3326221) (lf 3326221))) (node (node (lf 3959644171) (lf 1144013269854748718) (lf 3959644171) (lf 3959644171)) (node (lf 918844288368394372) (lf 119854821228622) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 1153049059767681072) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682362613892) (lf 8043600170231632674868) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082829) (lf 1026940569861783642) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919729) (lf 846767998940528654) (lf 17248919729) (lf 17248919729)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 126452763508782) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 981883680853704756) (lf 3825541157) (lf 3825541157)) (node (lf 12396576851988690042896) (lf 9372081021903331885156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 1153029266276384782) (lf 811059) (lf 811059))) (node (node (lf 7379454317793767374980) (lf 1135019265344110668) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716797751741530132) (lf 8412724203990356328502) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103972048137830297449857048) (lf 1044959918186889238) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089211) (lf 6789122479731647971354) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 123154228772960) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 112158239785036) (lf 105016045559979) (lf 105016045559979)) (node (lf 141302345441441) (lf 104465953480760) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440941) (lf 936852087592583204) (lf 3440941) (lf 3440941))) (node (node (lf 87971266199692) (lf 112155823800366) (lf 87971266199692) (lf 87971266199692)) (node (lf 5436416071) (lf 1135024762163740756) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 828739303424589836) (lf 811083) (lf 811083)) (node (lf 3490139) (lf 1153035866164822072) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 1035926877187244037) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9298122882434240004148) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 7969822183543728963604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5167521805) (lf 9060679758) (lf 5167521805) (lf 5167521805)) (node (lf 9002857884217955877012) (lf 8265060181606887161914) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 1022418281220735008) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720444884832141422) (lf 1153040262198132762) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 819738705199775878) (lf 1144039658134208517) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650796044470) (lf 8412724216084984234060) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 124807858847814) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 1153022670817132582) (lf 3424567) (lf 3424567))) (node (node (lf 270361) (lf 8053751854) (lf 270361) (lf 270361)) (node (lf 14564335817) (lf 1144040757645852756) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 846759202847375374) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309929) (lf 140751448539216) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 100064618807350) (lf 188423) (lf 188423)) (node (lf 61026184060943) (lf 7896044233139708969014) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726246480931749908) (lf 1022435872199081998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 126450682986501) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 8486466146488078221370) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620443) (lf 1022431475628900388) (lf 8523620443) (lf 8523620443)) (node (lf 3514795) (lf 7969822190140798730272) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 138547525812344) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 8053751886) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 104465416552496) (lf 3547567) (lf 3547567))) (node (node (lf 6778331173) (lf 1144037459110920238) (lf 6778331173) (lf 6778331173)) (node (lf 51132458688581) (lf 1035945570093285462) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 846764700405596174) (lf 7449927759) (lf 7449927759)) (node (lf 3473785) (lf 1153035867104346182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605869320014184452) (lf 1144016568994218042) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 1144014369366589494) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068102) (lf 1022431474555158548) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577650871) (lf 855785094336938006) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 1035945571099918422) (lf 14027071633) (lf 14027071633)) (node (lf 8120639529) (lf 1144016568390189114) (lf 8120639529) (lf 8120639529)) (node (lf 1040471) (lf 1022418282294476848) (lf 1040471) (lf 1040471)) (node (lf 3227925) (lf 936836689597956128) (lf 3227925) (lf 3227925))) (node (node (lf 12550627467) (lf 1008906378532012078) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649892996) (lf 123153356161102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282128667113555558440) (lf 17181728860) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 972880885953790008) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952419553286) (lf 9371765743541136310324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936861435992506508) (lf 9298194960918998990938) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15638077617) (lf 1153018271159943182) (lf 15638077617) (lf 15638077617)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 138547525812270) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1135006070466002996) (lf 7046897705) (lf 7046897705)) (node (lf 14027432137) (lf 1144052852273938552) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 1153035863346249742) (lf 2056437) (lf 2056437))) (node (node (lf 1812062219) (lf 1144026464598868044) (lf 1812062219) (lf 1812062219)) (node (lf 103916265447573) (lf 8486529194683838267446) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 1022418280818081818) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 1153009475872096282) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10182981044251920580612) (lf 1144037459110920197) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 8265105227498765598796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619360) (lf 972878681226281016) (lf 140752589619360) (lf 140752589619360)) (node (lf 3408175) (lf 104464611246116) (lf 3408175) (lf 3408175))) (node (node (lf 103364831641740) (lf 1135019264605519918) (lf 103364831641740) (lf 103364831641740)) (node (lf 5973286981) (lf 1035947767908483156) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1044938477039058956) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 1153049060304551992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 1135006071070359604) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 981883682867068980) (lf 3959808043) (lf 3959808043)) (node (lf 981902380672499858) (lf 1022398488803180558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 936852086518841364) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 139646433083399) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512781245968695334) (lf 981886979388588090) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725987057755) (lf 1022425977802244128) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445881521099734106302) (lf 846766900636844064) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963870385950048390) (lf 126451891093509) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 21475295280) (lf 8486529206778466173004) (lf 21475295280) (lf 21475295280)) (node (lf 134705812644037) (lf 17181728956) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359035) (lf 8560118009296671146032) (lf 3359035) (lf 3359035))) (node (node (lf 15100813457) (lf 1035945568885194798) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 8265123247394833252438) (lf 5302231115) (lf 5302231115)) (node (lf 893029) (lf 675618015605342222) (lf 893029) (lf 893029)) (node (lf 3539307) (lf 17181409372) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 1144014369970962486) (lf 1237127) (lf 1237127)) (node (lf 11142328842320922066958) (lf 9371783759039157452854) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5973401671) (lf 140752723230734) (lf 5973401671) (lf 5973401671)) (node (lf 8121147447) (lf 1153006177068728342) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 8053751815) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8412697184591615311930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794711) (lf 140752723410980) (lf 794711) (lf 794711)) (node (lf 3211529) (lf 104466222415904) (lf 3211529) (lf 3211529))) (node (node (lf 10805780629) (lf 1144052852743716988) (lf 10805780629) (lf 10805780629)) (node (lf 55530505150531) (lf 1008923970718318670) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227973) (lf 882802290162434096) (lf 3227973) (lf 3227973))) (node (node (lf 99517145063587) (lf 1144040757645852718) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388872717) (lf 1144031961552978006) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 7674566188674247294990) (lf 7449731119) (lf 7449731119)) (node (lf 3375485) (lf 1153040265822011472) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384583) (lf 963882476215304197) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 1035927976699134006) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 140752723279892) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66527500640313) (lf 1153022669743390742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 1008926172358901850) (lf 1812111379) (lf 1812111379)) (node (lf 101717107974297) (lf 981896874993238092) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321745) (lf 1022424879364341808) (lf 6510321745) (lf 6510321745)) (node (lf 3211543) (lf 140748226527264) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868939) (lf 1135007169977434158) (lf 120409073868939) (lf 120409073868939)) (node (lf 98531217785703672605851654) (lf 1135032458745249870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 6051171644292049518604) (lf 15638257833) (lf 15638257833)) (node (lf 3342673) (lf 972881985465417784) (lf 3342673) (lf 3342673))) (node (node (lf 127005875298467) (lf 8043618184630142189620) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 9372081016405773746266) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1071986469257216176) (lf 7674674275065304383502) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 100064484048942)))) (node (node (node (node (lf 1204357) (lf 837768495663366196) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1008905279020630068) (lf 15637749927) (lf 15637749927)) (node (lf 15101206729) (lf 1022401787203895308) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 119852807864327) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 9371981917422762115126) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866572952) (lf 1022425977399590938) (lf 123159866572952) (lf 123159866572952)) (node (lf 1711436585663037532) (lf 855785094605373466) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 810731505810817156) (lf 1035953265466703877) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 9298122895628379537484) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 124806918537272) (lf 827491) (lf 827491)) (node (lf 3195187) (lf 140748494962724) (lf 3195187) (lf 3195187))) (node (node (lf 2214780943) (lf 123151745400878) (lf 2214780943) (lf 2214780943)) (node (lf 7047159881) (lf 1026943867054456916) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 1153040261258608652) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 107764756742212) (lf 3391845) (lf 3391845)))) (node (node (node (lf 303109) (lf 918834388602028086) (lf 303109) (lf 303109)) (node (lf 2885984269) (lf 1008905280631341108) (lf 2885984269) (lf 2885984269)) (node (lf 51133264076869) (lf 1022407284896333838) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566517) (lf 882809990501924884) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370723237347941498886) (lf 119855827861588) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015777091751) (lf 1135009369000886330) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555767885) (lf 1044959918857977888) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249067261) (lf 855775199403229216) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410071) (lf 1135033558861054054) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 1135019264605880396) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 127558584090728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 891816092124102704) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 1008926169741606958) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 8412724221582542372950) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 6789095451536813932558) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 140750643249220) (lf 3391859) (lf 3391859)))) (node (node (node (lf 335879) (lf 963872583899070522) (lf 335879) (lf 335879)) (node (lf 3288719377) (lf 8043699250522946633782) (lf 3288719377) (lf 3288719377)) (node (lf 5839052823) (lf 1022405086275698708) (lf 5839052823) (lf 5839052823)) (node (lf 7986798679) (lf 7231844335302459260950) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 139646903238740) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 8412724206189379584058) (lf 1515577) (lf 1515577)) (node (lf 6107619407) (lf 124807321796646) (lf 6107619407) (lf 6107619407)) (node (lf 3326217) (lf 140750106132512) (lf 3326217) (lf 3326217))) (node (node (lf 14563942553) (lf 98961281417262) (lf 14563942553) (lf 14563942553)) (node (lf 97926681115941660810297348) (lf 1135024762163740750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 124808529150032) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 936845485690978352) (lf 3211591) (lf 3211591))) (node (node (lf 810740302977712260) (lf 6863008549512073887796) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114947140) (lf 1008926171352268890) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 1153009475066789902) (lf 17248936145) (lf 17248936145)) (lf 3473789))) (node (node (node (lf 1384581) (lf 1008918475643289676) (lf 1384581) (lf 1384581)) (node (lf 12282388643) (lf 8265105215404137693238) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1022418280549646358) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 972880883672088598) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013707411) (lf 1135026961791287386) (lf 12013707411) (lf 12013707411)) (node (lf 833265998702641304) (lf 112158239735884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510223393) (lf 96763667775536) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 846773497975144484) (lf 3227941) (lf 3227941))) (node (node (lf 12684894363) (lf 963872580610506798) (lf 12684894363) (lf 12684894363)) (node (lf 127008023060679) (lf 1144040757645852750) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 6493974566855176880140) (lf 909421) (lf 909421)) (node (lf 3490133) (lf 7969876246530466807864) (lf 3490133) (lf 3490133))) (node (node (lf 1035927981128999046) (lf 9371783757939645825076) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449747535) (lf 9298194964217533874272) (lf 7449747535) (lf 7449747535)) (node (lf 974965) (lf 882808890587643918) (lf 974965) (lf 974965)) (lf 8926167086))))) (node (node (node (node (node (lf 90119) (lf 125353251864622) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 9371864822732938641460) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 9371981942711529554020) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 936853185627815950) (lf 974931) (lf 974931))) (node (node (lf 1384601) (lf 112158239719429) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 981884782378696758) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 972859989528608790) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 140750240268310) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 1026943869403299936) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357163462682) (lf 1008918473160163404) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12986944727638820388896) (lf 103366441852984) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863))) (node (node (lf 12684894357) (lf 1135009369000722478) (lf 12684894357) (lf 12684894357)) (node (lf 1035945575395639430) (lf 1026938369496236116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909411) (lf 855785093665849356) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 1153030368606601272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 981883683739484212) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 1144013269855010868) (lf 15637815465) (lf 15637815465)) (node (lf 6107603027) (lf 124807187365900) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1153018271562596372) (lf 1859795) (lf 1859795))) (node (node (lf 13624369291) (lf 126452897726542) (lf 13624369291) (lf 13624369291)) (node (lf 9002857885867424759972) (lf 918836584202731578) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 137453652033738) (lf 1022407286104293408) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153060609606910140) (lf 140750106083354) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118207768879251) (lf 125353386246244) (lf 118207768879251) (lf 118207768879251)) (node (lf 140200551866551) (lf 981896877006602316) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 140749837393976) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 7231952430489609371686) (lf 3506485) (lf 3506485))) (node (node (lf 221199) (lf 119852807913518) (lf 221199) (lf 221199)) (node (lf 14027399365) (lf 1135032458745249876) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 5682272792713718054926) (lf 1859755) (lf 1859755)) (node (lf 3359079) (lf 972891881338503248) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1613957) (lf 1008906381149601846) (lf 1613957) (lf 1613957)) (node (lf 1351139264657915916) (lf 1135006070466347060) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 102762974726248130400632900) (lf 1022424877082640398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 936830092528189460) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 125353251864660) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 102262635135034) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441861204) (lf 124807187562532) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 855785095008026656) (lf 3162371) (lf 3162371))) (node (node (lf 3825475609) (lf 1144040758250029158) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 123151745450062) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 124807723843652) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 140750106263600) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 1026943867054456878) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1026938370838528086) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980484301) (lf 6051252710184853962766) (lf 16980484301) (lf 16980484301)) (node (lf 3408249) (lf 1153040265016705092) (lf 3408249) (lf 3408249)))) (node (node (node (lf 335897) (lf 102263507845178) (lf 335897) (lf 335897)) (node (lf 3959857203) (lf 1008906378532208694) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 124807187431444) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 846773497035620374) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136281) (lf 1026922977675739194) (lf 66524279136281) (lf 66524279136281)) (node (lf 1040475) (lf 124805710577702) (lf 1040475) (lf 1040475)) (node (lf 3162383) (lf 140750240350240) (lf 3162383) (lf 3162383))) (node (node (lf 6107389979) (lf 837769590141796398) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 1135026961187029070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 140752723837016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440973) (lf 104466222612536) (lf 3440973) (lf 3440973))) (node (node (lf 1368103) (lf 8264961099116549947444) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 9298185953719744233562) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 7305658328797149446158) (lf 15906513073) (lf 15906513073)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 8926461998) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 1008905279020580916) (lf 7046766629) (lf 7046766629)) (node (lf 12396644407632502259728) (lf 1135033558257041510) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 891790797719519246) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 1144026463994478597) (lf 1138699) (lf 1138699)) (node (lf 11363716796102272647188) (lf 1008906380142968886) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622509769) (lf 1022405086678351898) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 855771900465643546) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 123154362990688) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559963) (lf 1135019264605585484) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345375905) (lf 124807321944120) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457325) (lf 972880884611612708) (lf 3457325) (lf 3457325))) (node (node (lf 103364831690900) (lf 963882476215304238) (lf 103364831690900) (lf 103364831690900)) (node (lf 5973286983) (lf 1144031961552699476) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1153022669072302092) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 972878680756518968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 1035926879402246196) (lf 1597579) (lf 1597579)) (node (lf 385067) (lf 9371909858729212428340) (lf 385067) (lf 385067)) (node (lf 14430134419) (lf 124803965747212) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 828743701471100948) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 138547391594574) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857885867424645268) (lf 918836586618650682) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020317460381850) (lf 124807187529760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953151) (lf 140747823874074) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963853893275631750) (lf 1144039658604183652) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17047216314) (lf 1008918474770874444) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304280644) (lf 124809066807384) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473719) (lf 140750106181670) (lf 3473719) (lf 3473719))) (node (node (lf 6509830161) (lf 139646433132590) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 138546787582036) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 855766402102116366) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 118759873019992) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 1135007170581987382) (lf 319495) (lf 319495)) (node (lf 11142049619144025096206) (lf 8264979114614571089974) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 102762974726248130400518164) (lf 78071970103310) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 855768601662275606) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957263) (lf 126452897726548) (lf 5435957263) (lf 5435957263)) (node (lf 135802505322663) (lf 963872582892437562) (lf 135802505322663) (lf 135802505322663)) (node (lf 794715) (lf 1022435873675477028) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 828750298540867616) (lf 3547567) (lf 3547567))) (node (node (lf 10805780631) (lf 139646433427461) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 138546787287118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 1022435875957178438) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490115) (lf 1044939578966605872) (lf 3490115) (lf 3490115))) (node (node (lf 55528894308389) (lf 125352379449390) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 9298194958719975735382) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 855771899660337166) (lf 7449927727) (lf 7449927727)) (node (lf 3539321) (lf 1153040265150922822) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1106053) (lf 112159246368844) (lf 1106053) (lf 1106053)) (node (lf 3959840787) (lf 981884780365381686) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 1022435872601735188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440295513) (lf 7305739397988488773654) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14027202705) (lf 117655797940229) (lf 14027202705) (lf 14027202705)) (node (lf 8120639513) (lf 9372080998813587701818) (lf 8120639513) (lf 8120639513)) (node (lf 1040463) (lf 124807187660848) (lf 1040463) (lf 1040463)) (node (lf 3277077) (lf 1153035864554209312) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 1026920777309929518) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 1135030259721961550) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893)) (node (lf 3211601) (lf 103366441795640) (lf 3211601) (lf 3211601))) (node (node (lf 100616656707747) (lf 837768491972378676) (lf 100616656707747) (lf 100616656707747)) (node (lf 8707800064226900869260) (lf 9371981937213971415130) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248690353) (lf 846777894545326094) (lf 17248690353) (lf 17248690353)) (lf 8926167047)))) (node (node (node (node (lf 548899) (lf 139646903238702) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1144013269854961716) (lf 11342766245) (lf 11342766245)) (node (lf 15101206733) (lf 124805308178464) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 1153040261392826382) (lf 2007267) (lf 2007267))) (node (node (lf 9597722763) (lf 8926167118) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 1026920778652483638) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687640) (lf 124807187480602) (lf 123159866687640) (lf 123159866687640)) (node (lf 1711436586065756252) (lf 846773497304055834) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 83418980840614172431630340) (lf 1144037459580928096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 8412679180088710447180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589553824) (lf 1022435875017654328) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440943) (lf 882795693092667428) (lf 3440943) (lf 3440943))) (node (node (lf 2214813719) (lf 1144026463994478638) (lf 2214813719) (lf 2214813719)) (node (lf 7047028805) (lf 119854821228628) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 140750105968652) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 12752224348) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 1144013270325116980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 9298140896832749518900) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076883) (lf 1022399588314824718) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131061) (lf 972880883537870868) (lf 8121131061) (lf 8121131061))) (node (node (lf 3154255887) (lf 139647037456462) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968695318) (lf 1008908577555464250) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398294605) (lf 1022431475360464928) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153061709118619838) (lf 7231862355198526914592) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1253401) (lf 126452763656294) (lf 1253401) (lf 1253401)) (node (lf 21475295264) (lf 1026932873280389196) (lf 21475295264) (lf 21475295264)) (node (lf 134705812644005) (lf 17181925564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391803) (lf 1153022671488221232) (lf 3391803) (lf 3391803))) (node (node (lf 123156108083344) (lf 117655797940270) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107537483) (lf 981902374564741206) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 8559964868217642598414) (lf 8389501005) (lf 8389501005)) (node (lf 3285391) (lf 140753059151976) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 102263641718842) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 918834384776822838) (lf 1450033) (lf 1450033)) (node (lf 7986683991) (lf 140754333843470) (lf 7986683991) (lf 7986683991)) (node (lf 8523800679) (lf 6789122477532624715798) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 9060679764) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 981886981401952314) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620431) (lf 1022413883576811558) (lf 8523620431) (lf 8523620431)) (node (lf 3227913) (lf 936852087324147744) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 1144052852273938439) (lf 12416393365) (lf 12416393365)) (node (lf 55531042054213) (lf 1026938369496236110) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 1153029268558086192) (lf 3260741) (lf 3260741))) (node (node (lf 125905424130211) (lf 138546787581998) (lf 125905424130211) (lf 125905424130211)) (node (lf 51132727140365) (lf 9372081014206750490710) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958119) (lf 7969714093854136991758) (lf 1958119) (lf 1958119)) (node (lf 3391869) (lf 140751447752784) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646727) (lf 963882476215304199) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 100063611879478) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 1022405086409916438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164312) (lf 104466222333974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422773267) (lf 1035947767908483077) (lf 3422773267) (lf 3422773267)) (node (lf 833265998702641304) (lf 1008918473160114252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321697) (lf 1022425978875985968) (lf 6510321697) (lf 6510321697)) (node (lf 3277079) (lf 1153049058693939232) (lf 3277079) (lf 3277079))) (node (node (lf 981886983751221386) (lf 918836583665713198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821732469624815622) (lf 1144039658134208590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481)) (node (lf 3391829) (lf 104465953423416) (lf 3391829) (lf 3391829))) (node (node (lf 819747502366670982) (lf 8264979113515059462196) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535523139599) (lf 1026943868396666976) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153052362329948336) (lf 828740402936217614) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 102263507337262)))) (node (node (node (node (lf 1335429) (lf 918833288956182580) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1026919677798547508) (lf 11879653541) (lf 11879653541)) (node (lf 15101206673) (lf 1022405085738827788) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 720657310414012436) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 119855827861582) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 1135007169977974838) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1022431474957811738) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 7969822186842263846938) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 1035953267681312868) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 9371909871923351961676) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 101163324899384) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 6789194543922755797030) (lf 3375413) (lf 3375413))) (node (node (lf 270359) (lf 125351037091886) (lf 270359) (lf 270359)) (node (lf 13490512069) (lf 1035951066443415636) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 5534689832924518449166) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 1044942878306795588) (lf 3424613) (lf 3424613)))) (node (node (node (lf 565253) (lf 100064618512438) (lf 565253) (lf 565253)) (node (lf 3288637453) (lf 9298167918430513791028) (lf 3288637453) (lf 3288637453)) (node (lf 51133264076821) (lf 1022413881966198798) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 972881983049498644) (lf 7852564565) (lf 7852564565))) (node (node (lf 79174434898054) (lf 123151745449989) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015777091735) (lf 1144016568389845050) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057749) (lf 140752723378208) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304359002337) (lf 1153012774809681952) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1144026463994839116) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 17181728958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 936852088397889584) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 1026940568519524398) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1008923972329013334) (lf 14698520779) (lf 14698520779)) (node (lf 2072813) (lf 855768601125404686) (lf 2072813) (lf 2072813)) (node (lf 3424627) (lf 1044943977952641094) (lf 3424627) (lf 3424627)))) (node (node (node (lf 598023) (lf 1008908580038639674) (lf 598023) (lf 598023)) (node (lf 401425) (lf 8265060179407863906358) (lf 401425) (lf 401425)) (node (lf 119311441748167) (lf 1022407285298987028) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 7969714098252183502870) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715087) (lf 139646433132551) (lf 10805715087) (lf 10805715087)) (node (lf 3825655861) (lf 8486511182484352008250) (lf 3825655861) (lf 3825655861)) (node (lf 8523571287) (lf 1022424878693253158) (lf 8523571287) (lf 8523571287)) (node (lf 3195149) (lf 882809991307231264) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 981883680853491758) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115943860034904068) (lf 1144031961552699470) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 1153035865627951152) (lf 3227975) (lf 3227975))) (node (node (lf 1026913085091496068) (lf 819754093462863924) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947084) (lf 9298167939321234718810) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936113) (lf 6789140487533087719438) (lf 17248936113) (lf 17248936113)) (lf 3506557))) (node (node (node (lf 1646725) (lf 1008918475777507404) (lf 1646725) (lf 1646725)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 124807187447830) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543862660726840) (lf 140750106050582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161191059) (lf 1135026961925505114) (lf 14161191059) (lf 14161191059)) (node (lf 101717040758936) (lf 1135019264605536332) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555800657) (lf 124806381666352) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260709) (lf 855780697229885476) (lf 3260709) (lf 3260709))) (node (node (lf 10403094669) (lf 981886979388424238) (lf 10403094669) (lf 10403094669)) (node (lf 963880284776317062) (lf 138546787582030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893027) (lf 855771899526119436) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 882806688208945208) (lf 3178841) (lf 3178841))) (node (node (lf 1035927981061849222) (lf 918833285667848244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465167) (lf 9371981940512506298464) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 936852086116188174) (lf 958563) (lf 958563)) (lf 9060384814))))) (node (node (node (node (node (lf 155655) (lf 125353386082350) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 98961684283444) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 1135032458745413732) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 104463134851086) (lf 974899) (lf 974899))) (node (node (lf 1646745) (lf 112159246712908) (lf 1646745) (lf 1646745)) (node (lf 11363446580124630417428) (lf 9298140897932261146678) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103972048106303450790821912) (lf 1022435872735952918) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 1153040261929697302) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 1035951066443415557) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163397146) (lf 1026932871938080844) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 141302345441489) (lf 124807187726392) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 1153022670682914852) (lf 3375405) (lf 3375405))) (node (node (lf 12684894349) (lf 1144016568389681198) (lf 12684894349) (lf 12684894349)) (node (lf 1646665) (lf 1035945568885194836) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7231952416195958210572) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 7969930289725995352120) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 1008905281503756340) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 8265105214304626065460) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 855785094202720276) (lf 1859763) (lf 1859763))) (node (node (lf 7453250302387237781643) (lf 8053702661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 7896125300132025040954) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453652033690) (lf 1022408385615937568) (lf 137453652033690) (lf 137453652033690)) (node (lf 1139548161054703804) (lf 104463940157466) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118209782161559) (lf 1135032459349426276) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819316918) (lf 9298140910026889052236) (lf 12819316918) (lf 12819316918)) (node (lf 1859747) (lf 15235268796) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 7969822193439333613606) (lf 3522869) (lf 3522869))) (node (node (lf 188431) (lf 123151745450030) (lf 188431) (lf 188431)) (node (lf 14564270277) (lf 1144039658134208596) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 5903633721598635327502) (lf 2056363) (lf 2056363)) (node (lf 3457383) (lf 114361826508880) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 1026920779524898870) (lf 1105927) (lf 1105927)) (node (lf 1351139265060569100) (lf 1144013269855305780) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 102762974726248130400632852) (lf 1022425976594284558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 1153040261795479572) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 125351037140999) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841239) (lf 1144016568389894202) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510305367) (lf 1022424878559035428) (lf 6510305367) (lf 6510305367)) (node (lf 3260675) (lf 7231952427191074488352) (lf 3260675) (lf 3260675))) (node (node (lf 5972959257) (lf 138546787581957) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 125351037141070) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1044959921273897028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 882809992380973104) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 123153356161070) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9298185951520720978006) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6493974567954688507918) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 140750642446404) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598041) (lf 1135009369605242938) (lf 598041) (lf 598041)) (node (lf 3557187603) (lf 100063611830326) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 1022424877485293588) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1153018271696814102) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 1026938369496236039) (lf 14026940557) (lf 14026940557)) (node (lf 8120639541) (lf 9371972912422530613306) (lf 8120639541) (lf 8120639541)) (node (lf 8523538511) (lf 1044959919260631078) (lf 8523538511) (lf 8523538511)) (node (lf 3178773) (lf 7674737335355692335136) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 100060793061422) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1144034160575987790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 127558583386204) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 882808893406216248) (lf 3457357) (lf 3457357))) (node (node (lf 56628540203047) (lf 819754096281436212) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 9371972930014716657754) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1153012773601722382) (lf 17248886993) (lf 17248886993)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 9060679726) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 1035926877187457076) (lf 3825606697) (lf 3825606697)) (node (lf 12396644407632368042000) (lf 1144040757646000230) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 1153030365788028942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1006739467) (lf 1144026464464650316) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 9298167919530025418806) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 1022407285701640218) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 7969714100451206758426) (lf 2056379) (lf 2056379))) (node (node (lf 46732801155093) (lf 1135030260326170720) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 1144026463994544204) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589619408) (lf 1022424879901212728) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522861) (lf 103365099618340) (lf 3522861) (lf 3522861))) (node (node (lf 103364831690892) (lf 1008918473160097838) (lf 103364831690892) (lf 103364831690892)) (node (lf 7047028807) (lf 1008926169741606996) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 104466222252044) (lf 614443) (lf 614443)) (node (lf 3195229) (lf 1153040264211398712) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1335443) (lf 98964972961844) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 8265123228703135580212) (lf 352291) (lf 352291)) (node (lf 14698569923) (lf 1044959917515800588) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 1153022669609173012) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758472331) (lf 138547525812302) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 9371864826031473524794) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 124807321747488) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358887615) (lf 1153049058291286042) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7896026202252887867526) (lf 1144039658134208519) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17047216310) (lf 9298167931624653324364) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076773038304280612) (lf 15235252316) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 846777896827027504) (lf 3522871) (lf 3522871))) (node (node (lf 794657) (lf 1008923970718318638) (lf 794657) (lf 794657)) (node (lf 15638143177) (lf 139646433427540) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 7231799294908138962958) (lf 8389501029) (lf 8389501029)) (node (lf 3391851) (lf 140751985410136) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 1135007170716205110) (lf 581639) (lf 581639)) (node (lf 11142328842871013457958) (lf 837769594302578742) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1761367) (lf 124804099964942) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7969687076654419230742) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 8053751813) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 9371909862027747311674) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272591) (lf 124805576359972) (lf 6510272591) (lf 6510272591)) (node (lf 3383707) (lf 8560118000500578123808) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 139646903238776) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 139646433132622) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 108858295681094) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178821) (lf 140750240481328) (lf 3178821) (lf 3178821))) (node (node (lf 6778429477) (lf 1144039658134208558) (lf 6778429477) (lf 6778429477)) (node (lf 51132458688525) (lf 9371981935014948159574) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 7231844330904412749838) (lf 8523735119) (lf 8523735119)) (node (lf 3187075) (lf 140750776664134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187975) (lf 112159112200268) (lf 1187975) (lf 1187975)) (node (lf 92484965266054652776169490) (lf 1008906378532257846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108004270019068054) (lf 124804502618132) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440295481) (lf 7969822184643240591382) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1204243) (lf 1135024762902249558) (lf 1204243) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 112155823816780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843297) (lf 138001327194160) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 972865486616985632) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 1035927976698888238) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 1144037459110920270) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 5534662810227242549260) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244369) (lf 140750106329144) (lf 3244369) (lf 3244369))) (node (node (lf 127004935774371) (lf 837768492375031860) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062963875027697804) (lf 1135026961187274842) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153052362330144976) (lf 855785093800067086) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 126452897726469)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 963869282075836468) (lf 11879653543) (lf 11879653543)) (node (lf 123709085556881) (lf 1022395190134030348) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 140747018567694) (lf 2007251) (lf 2007251))) (node (node (lf 10403029131) (lf 9060384846) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 9371972910223507357750) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 124807321698330) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690716) (lf 1153018271965249562) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12147925139) (lf 1144037459110920199) (lf 12147925139) (lf 12147925139)) (node (lf 9224218816401005428890) (lf 8486466156383682871372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 972878682836893752) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457327) (lf 8560172045895129923620) (lf 3457327) (lf 3457327))) (node (node (lf 2214813711) (lf 5637783598) (lf 2214813711) (lf 2214813711)) (node (lf 5973352521) (lf 1135026961187029076) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 7969876222341210996748) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 17181425852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 1144013270459334708) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 9371927873127721943092) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369429) (lf 1022401787338113038) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 103364025876500) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301739535) (lf 117656670355540) (lf 5301739535) (lf 5301739535)) (node (lf 105015777091763) (lf 1035930175722340410) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725718605909) (lf 1022435873407041568) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153061709118554302) (lf 738678305993293856) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1677910037) (lf 126452897874022) (lf 1677910037) (lf 1677910037)) (node (lf 21475229728) (lf 9371972922318135263308) (lf 21475229728) (lf 21475229728)) (node (lf 128108474179749) (lf 124807724646468) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 104466222546992) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1135024762163740718) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 1024109) (lf 1153003977508569102) (lf 1024109) (lf 1024109)) (node (lf 3482023) (lf 972885284402954308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 102263507550266) (lf 1630343) (lf 1630343)) (node (lf 401455) (lf 918834385179476022) (lf 401455) (lf 401455)) (node (lf 5973401623) (lf 1022399588717477908) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 846764700942467094) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 138547391594580) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 9298140900131284402234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794703) (lf 1022418281623388198) (lf 794703) (lf 794703)) (node (lf 3260681) (lf 972880884343177248) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 1144052852877934716) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 1035945568885194830) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1022435876628267088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 8560181059691454447664) (lf 3342661) (lf 3342661))) (node (node (lf 125906229436579) (lf 139646433427502) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132458639373) (lf 8412724223781565628506) (lf 51132458639373) (lf 51132458639373)) (node (lf 2089199) (lf 720654011879129102) (lf 2089199) (lf 2089199)) (node (lf 3416479) (lf 140751984623704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 963882479503720524) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 1144014369366638646) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 882808891124514838) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 1035947770123173978) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857256) (lf 1026932871938031692) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288977) (lf 1022431476434206768) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 6789149506826970382372) (lf 3326231) (lf 3326231))) (node (node (lf 10805797013) (lf 102259816349742) (lf 10805797013) (lf 10805797013)) (node (lf 98531217821735768226848774) (lf 126451891093582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 5903633720499123699724) (lf 15638241449) (lf 15638241449)) (node (lf 3424597) (lf 140750240546872) (lf 3424597) (lf 3424597))) (node (node (lf 1035920284480454790) (lf 837768494790950964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465223) (lf 9298185957018279116896) (lf 5436465223) (lf 5436465223)) (node (lf 1153052362061512880) (lf 1153022669206519822) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 8926117934)))) (node (node (node (node (lf 1597573) (lf 98964972617780) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 1035926877187506228) (lf 12416524453) (lf 12416524453)) (node (lf 1008921229187940496) (lf 1022407284762116108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 6789140490831622602772) (lf 2023603) (lf 2023603))) (node (node (lf 11476787339) (lf 123154228576334) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 1144014369366933558) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 1022435873004388378) (lf 6241869851) (lf 6241869851)) (node (lf 1153060609606975724) (lf 828747000005984282) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838921751) (lf 125352379449349) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 8265123241897275113548) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075)) (node (lf 3391797) (lf 846773498109362214) (lf 3391797) (lf 3391797))) (node (node (lf 270351) (lf 8053702702) (lf 270351) (lf 270351)) (node (lf 14027399367) (lf 123153356161108) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 5903624714399380570126) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 140750643232836) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155205) (lf 963870384741597238) (lf 1155205) (lf 1155205)) (node (lf 1351106279309082636) (lf 9371954894725486215220) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 48933972254741) (lf 1022418280012775438) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 104463537504276) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174434898054) (lf 123154228576340) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802505339063) (lf 963872580610719802) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057741) (lf 1022408385884373028) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249067233) (lf 846773497706709024) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214797333) (lf 1144040757645852677) (lf 2214797333) (lf 2214797333)) (node (lf 97322144410151951708749891) (lf 9372081008709192351820) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 972880885416919088) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 119854821228590) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 9298167937122211463254) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 7969687072256372719630) (lf 1941709) (lf 1941709)) (node (lf 3539315) (lf 118760007237720) (lf 3539315) (lf 3539315)))) (node (node (node (lf 204817) (lf 1008908580172857402) (lf 204817) (lf 204817)) (node (lf 11879645328) (lf 9371864823832450269238) (lf 11879645328) (lf 11879645328)) (node (lf 119311441748119) (lf 1022408384810631188) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 720658409925640214) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456911) (lf 139647037456468) (lf 11879456911) (lf 11879456911)) (node (lf 31339772813353) (lf 1008908579166224442) (lf 31339772813353) (lf 31339772813353)) (node (lf 745559) (lf 1022425978204897318) (lf 745559) (lf 745559)) (node (lf 3244301) (lf 936853186835775520) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1008905279020367918) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1008926169741606990) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 140752723771472) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 1153040263674527792) (lf 3260743) (lf 3260743))) (node (node (lf 8412526037914533249156) (lf 819754093865517108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 9371954915616207143002) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040730801) (lf 738668410388643854) (lf 16040730801) (lf 16040730801)) (lf 3539325))) (node (node (node (lf 1253521) (lf 1026932874152804428) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 963870383869182006) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1022424877619511318) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 882809990636142614) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403111059) (lf 1144034160575987719) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 1144026463994495052) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555800609) (lf 1044959919931719728) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309861) (lf 792723700545093668) (lf 3309861) (lf 3309861))) (node (node (lf 12684845205) (lf 1008908577555300398) (lf 12684845205) (lf 12684845205)) (node (lf 1035937878814244998) (lf 139646433427534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007725) (lf 846773496364531724) (lf 1007725) (lf 1007725)) (node (lf 3211609) (lf 1153029269094957112) (lf 3211609) (lf 3211609))) (node (node (lf 1384489) (lf 7896125296833490157620) (lf 1384489) (lf 1384489)) (node (lf 61028331806735) (lf 1135030259722158176) (lf 61028331806735) (lf 61028331806735)) (node (lf 958547) (lf 103363623223310) (lf 958547) (lf 958547)) (lf 119855827861550))))) (node (node (node (node (node (lf 548871) (lf 126450682675205) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 963869282075787316) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 1144039658134372452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 140750240202766) (lf 811091) (lf 811091))) (node (node (lf 1646761) (lf 1135019265209892940) (lf 1646761) (lf 1646761)) (node (lf 11363716797751741530148) (lf 9371927874227233570870) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103972048137830297584074776) (lf 124804636835862) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 140747555438614) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 1035951068658057312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1035940071327039564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 103366442049592) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391789) (lf 104466222448676) (lf 3391789) (lf 3391789))) (node (node (lf 12684796045) (lf 112155421147182) (lf 12684796045) (lf 12684796045)) (node (lf 4899528773) (lf 117655797940308) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7674674273965792755724) (lf 909355) (lf 909355)) (node (lf 3473755) (lf 936849883737489464) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 1026919680013271092) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 963869284357554228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7231952420594004721684) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 8926462030) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 8043699252721969889338) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 137453651968154) (lf 1022413883174158368) (lf 137453651968154) (lf 137453651968154)) (node (lf 2089087) (lf 140750240301082) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 1135032459483644004) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796044470) (lf 9371927886321861476428) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 124807724630084) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8560118003799113007142) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 125351037141038) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 1135033558256894036) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 6789077437138304417806) (lf 1663147) (lf 1663147)) (node (lf 3539303) (lf 1044949475376562256) (lf 3539303) (lf 3539303)))) (node (node (node (lf 122887) (lf 100064484589622) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 9372080995515052818484) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974708232082422267924) (lf 1022431474152505358) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138554908639412) (lf 140747421220884) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2214731791) (lf 125353386082388) (lf 2214731791) (lf 2214731791)) (node (lf 100617327796375) (lf 8265105217603160948794) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305359) (lf 1022425978070679588) (lf 6510305359) (lf 6510305359)) (node (lf 3416479) (lf 7674674284960909033504) (lf 3416479) (lf 3416479))) (node (node (lf 5973155865) (lf 138547391594616) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 126450682986574) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 140752723673156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 972881984928546864) (lf 3522881) (lf 3522881))) (node (node (lf 6778298403) (lf 1135030259721961518) (lf 6778298403) (lf 6778298403)) (node (lf 44535388921869) (lf 9371972927815693402198) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 6789122473134578204686) (lf 8523735143) (lf 8523735143)) (node (lf 3449251) (lf 936857580318883910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598057) (lf 1144016568860000314) (lf 598057) (lf 598057)) (node (lf 3959873587) (lf 1135007169977630774) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1022425976996937748) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 846777895082197014) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 1026938371845161046) (lf 11879587985) (lf 11879587985)) (node (lf 66524279119913) (lf 9371981919621785370682) (lf 66524279119913) (lf 66524279119913)) (node (lf 712783) (lf 140752723427366) (lf 712783) (lf 712783)) (node (lf 3195157) (lf 7969930276531855818784) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 963870381587218478) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 1026943867054456910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 17180680284) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 936852088934760504) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 9297978767246163886132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697860) (lf 1035947769116541018) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248886961) (lf 846773496498749454) (lf 17248886961) (lf 17248886961)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 138547391594542) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 98964100202548) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556937) (lf 9372081023002843512934) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 936826793993306126) (lf 2023669) (lf 2023669))) (node (node (lf 1812045835) (lf 1144026463994478599) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447589) (lf 9371954895824997842998) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687688) (lf 1022413882771505178) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 720660608948895770) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 1135030260460388448) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 8043744298613848326220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 1022431476971077688) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359023) (lf 140750106165284) (lf 3359023) (lf 3359023))) (node (node (lf 103364428988556) (lf 112158239719470) (lf 103364428988556) (lf 103364428988556)) (node (lf 5436416069) (lf 1026940568519524436) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 972880883000999948) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342685) (lf 140749837140024) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1597587) (lf 98964099989511) (lf 1597587) (lf 1597587)) (node (lf 483371) (lf 8412697181293080428596) (lf 483371) (lf 483371)) (node (lf 14698569875) (lf 140752723214348) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 882808890990297108) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758505101) (lf 139646903238734) (lf 13758505101) (lf 13758505101)) (node (lf 31339772698647) (lf 102260219166778) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817037) (lf 1022424878290599968) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153061709118619886) (lf 6789140497428692369440) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 963870386017198214) (lf 1144039658738401380) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825606689) (lf 9371954907919625748556) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 127558584074344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 828759094633889840) (lf 3277113) (lf 3277113))) (node (node (lf 15100813465) (lf 1026938369496236078) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1144052852273938516) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 7969669057857863204878) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 127555966140508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1171591) (lf 1144014369836744758) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457934) (lf 9297996782744185028662) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48934106587159) (lf 1044959917650018318) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 693636812161368086) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 8926462036) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 8265123232001670463546) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620439) (lf 1044959919126413348) (lf 8523620439) (lf 8523620439)) (node (lf 3178761) (lf 1153022670414479392) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 139647037456504) (lf 14563877015) (lf 14563877015)) (node (lf 46734412128323) (lf 981902372551442510) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608413863) (lf 124807858061382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 7674728336952530599984) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414891845003001860) (lf 126451891093550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140421) (lf 1135024762164019286) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 7305631307199385174030) (lf 8523735087) (lf 8523735087)) (node (lf 3219847) (lf 972891874896052304) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253511) (lf 112159246417996) (lf 1253511) (lf 1253511)) (node (lf 12282405043) (lf 1026920777310175286) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440164409) (lf 828744800982728726) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1543675923) (lf 1008926172224684122) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974313) (lf 963882476215320652) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321753) (lf 124807321878576) (lf 6510321753) (lf 6510321753)) (node (lf 3162391) (lf 1153040262600785952) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 100063611633710) (lf 120409073868947) (lf 120409073868947)) (node (lf 98530627489893313900199942) (lf 125352379449422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 5903597691702104670220) (lf 15638257865) (lf 15638257865)) (node (lf 3260753) (lf 936853188446388280) (lf 3260753) (lf 3260753))) (node (node (lf 127005875314855) (lf 7896044232040197341236) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062962225558880396) (lf 1144034160576233562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153052362330144944) (lf 7305739393590442262542) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 98964972404782)))) (node (node (node (node (lf 1138821) (lf 819754097153851444) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 981883680853753908) (lf 12416524455) (lf 12416524455)) (node (lf 14027432081) (lf 1022399588180606988) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 1153049057485979662) (lf 2007219) (lf 2007219))) (node (node (lf 11476770955) (lf 117656804573262) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1035927977907241014) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 1022424877887946778) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347548) (lf 846777895350632474) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12147957909) (lf 1144037459715145824) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 963882478497087564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 101161714286648) (lf 1859683) (lf 1859683)) (node (lf 3522863) (lf 1153040262869221412) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 119852807864366) (lf 270363) (lf 270363)) (node (lf 7047094345) (lf 1144034160575987796) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 8560172032700990390284) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 972885284268736580) (lf 3375461) (lf 3375461)))) (node (node (node (lf 172037) (lf 837769595174993974) (lf 172037) (lf 172037)) (node (lf 102266058326154) (lf 8412724202890844700724) (lf 102266058326154) (lf 102266058326154)) (node (lf 51132995624981) (lf 1022405085873045518) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 140750106034196) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 117656804573268) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 102262635085882) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 124805307924512) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 6789149504627947126816) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214797335) (lf 1135033558256893957) (lf 2214797335) (lf 2214797335)) (node (lf 175925618933792) (lf 9371981929517390020684) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705543946405) (lf 118760007295064) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473723) (lf 882808892869345328) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 1144031961552699438) (lf 11208532131) (lf 11208532131)) (node (lf 6107521035) (lf 9371927891819419615318) (lf 6107521035) (lf 6107521035)) (node (lf 893005) (lf 5903651735997144842254) (lf 893005) (lf 893005)) (node (lf 3359091) (lf 107764890959940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 204807) (lf 102263641767994) (lf 204807) (lf 204807)) (node (lf 3288719401) (lf 7896125297933001785398) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 1022401787740766228) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 855771900197208086) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 138547525812308) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 9371927876426256826426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040481) (lf 124807187578918) (lf 1040481) (lf 1040481)) (node (lf 3293449) (lf 103364831182880) (lf 3293449) (lf 3293449))) (node (node (lf 12416458905) (lf 837768490630152238) (lf 12416458905) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 117655797940302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 114355853819984) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 1153030368069730352) (lf 3162439) (lf 3162439))) (node (node (lf 125906229469349) (lf 1144052852273938478) (lf 125906229469349) (lf 125906229469349)) (node (lf 59929625468941) (lf 8486511200076538052698) (lf 59929625468941) (lf 59929625468941)) (node (lf 17114718439) (lf 8560009904213916385294) (lf 17114718439) (lf 17114718439)) (lf 3441021))) (node (node (node (lf 1253509) (lf 981896878013235276) (lf 1253509) (lf 1253509)) (node (lf 12550856883) (lf 8043744286519220420662) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1022413882503069718) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466033208) (lf 891816090379272214) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403094675) (lf 119854821228549) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857240) (lf 1035940071326990412) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288929) (lf 1022435874480783408) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 6789194542823244169252) (lf 3195173) (lf 3195173))) (node (node (lf 10805797005) (lf 102260219002926) (lf 10805797005) (lf 10805797005)) (node (lf 118210990497987) (lf 1135033558256894030) (lf 118210990497987) (lf 118210990497987)) (node (lf 1049465172316979368) (lf 6051252709085342334988) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473749) (lf 7674728341350577111096) (lf 3473749) (lf 3473749))) (node (node (lf 8486322021408760414342) (lf 9297996781644673400884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523106831) (lf 9371972933313251541088) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153051262549885104) (lf 104466222268430) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 5234868231)))) (node (node (node (node (lf 1138823) (lf 98964972666932) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 98964100251700) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 846773496901402644) (lf 2056419) (lf 2056419))) (node (node (lf 13624270987) (lf 123154362794062) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 9372080996614564446262) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584816600607743361050) (lf 124804905271322) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445872513900345131196) (lf 1153022670011826202) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84023517546404981246148614) (lf 125353252028516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091061) (lf 8412697194487219961932) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 140749837197368) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 8560081975002093977638) (lf 3424565) (lf 3424565))) (node (node (lf 1812127759) (lf 138546787237934) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 1135030259721961556) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 666610816350584846) (lf 1958059) (lf 1958059)) (node (lf 3506533) (lf 972886383780364358) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1220741) (lf 963870384875814966) (lf 1220741) (lf 1220741)) (node (lf 1351139265060618276) (lf 9371972909123995729972) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 64327672045637) (lf 124807187382286) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 140750240251924) (lf 7852433461) (lf 7852433461))) (node (node (lf 9664848006) (lf 123151745449991) (lf 9664848006) (lf 9664848006)) (node (lf 101717107859607) (lf 981886979388637242) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 1022413883442593828) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050849) (lf 1153018272367902752) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 117653516222542) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1022431477776384068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 103365904924720) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 1135026961187029038) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 9371954913417183887446) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 693632414114856974) (lf 16980484325) (lf 16980484325)) (node (lf 3252619) (lf 140751985426520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 335889) (lf 1026922978548154426) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 963870381587415094) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1022413882368851988) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 8560009908611962896406) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940559) (lf 981902375571374166) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 9298167921729048674362) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523571279) (lf 1022431475763118118) (lf 8523571279) (lf 8523571279)) (node (lf 3260685) (lf 972881983854805024) (lf 3260685) (lf 3260685))) (node (node (lf 3959644179) (lf 98964099989550) (lf 3959644179) (lf 3959644179)) (node (lf 125907840344261) (lf 1026940568519524430) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 124809066020952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 140749300269104) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682161262724) (lf 7896026217641687826484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919761) (lf 1153011674090078222) (lf 17248919761) (lf 17248919761)) (lf 3359103))) (node (node (node (lf 1384593) (lf 1035940071326973957) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 9298122883533751631926) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1022425977131155478) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 936853186164686870) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 1144034161180262490) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 963882476215369804) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 140752723509296) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 1153018272636338212) (lf 3162407) (lf 3162407))) (node (node (lf 12684845197) (lf 1026922976333217838) (lf 12684845197) (lf 12684845197)) (node (lf 8486466154191170060422) (lf 1144052852273938510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 855780695619272716) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 7674737348549831868472) (lf 3277145) (lf 3277145))) (node (node (lf 2751782949) (lf 8043699249423435006004) (lf 2751782949) (lf 2751782949)) (node (lf 5302214671) (lf 1144037459111116896) (lf 5302214671) (lf 5302214671)) (node (lf 958515) (lf 140750105985038) (lf 958515) (lf 958515)) (lf 123154228576302))))))
set_option maxRecDepth 524288 in
private def p31640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c398c67f0fbd1b363668730a23718d42d686918cfe1a4288cc55d04a617ba88bc7210e171ed43855115807a010c20983f0a2271ca43eb5111835a32ea77ac03f00821e9e6318cc305063412396c26105b614642e5865b03ca3bd4158855d0e5a15243a487a6a21f08c482946938cfe1a4a7f8c2311fe144362e985eea08f09540e68efe9e470c8c79147df8d22411c3ef510b835a0cca884c7dd220f1d1c19850758cfe41d434850e3887a438a22dc45b0c5144060e69100a1fb073487e510584c60a1a87cc7e920e5421e84390f8a20709c418c82a8a20316c428c863d04c20b6c29682870f3b1e743da8720a1ff08bc82950fd8c7a14642d88255045614b411f90fb8f361f1c38450f184aa43c287cc26105b60ac287bc59f0be543d638a87369b870e546e15005a00a1832387c7e10e1d43860ff8ce49b8743840344d7780ea01e412e4d719aee00f40208d71019a370a6bbc03d008235da791c5d50d6135de06380c51aed3bd602080431dea3c9c2948f229d9b174c2aa4ec59f223c142948f7c9d5f01040218eaf1d9a14a476250f3a0061cfa878c22b049943be13b82d0a1db1ed43ce46d38f7e1b4c03450eb881643068608068a1d318d42d68519054e0714296869121cf1e6c3e387d68ddf1f3437750c982ae43223dcc7d50f72183236ac6d500d1438e871811121cb1df4373c7cf0dcd438e1c88488a1c31b6c36850dd8962437286fcb8d097e2c7286ec4b7096a2c0a86dd0db098a131c2648b5aa1b7436c5b684d9177d436e26d84df16a143665ae84e5176113365db84cd16c9435e26784d3169d435686a90d7165a12cc5cf50d7895a12bc58550d597b62c9425c8b94a1a7106c04447298f8e1ca2868c63d0f771f1c3dd860c8e3b1f5438e46e38f9a1b8a85dd0d121762ed2868c4db09ca2d8a867c76b0db71f3c36d50cd86560b42865c1592193039c04450c781d20222862c4b1171d2d4e26d84df16a51b5636a81110f661baa820c06920821dfa861c069081a430636987bf0ed91be63df86f8a17f24ac4978088a17b056c04450bb89be2d6285cc22f060942de213834706f542d60bc8ee08f171cec3a4878aa1671a2432f85d70d6142c607381b2a117422c358495f92be41dc4fa495f92be16ec52150af81d60222856c7490e7542ae1aa8fc4a10f1cac3d2c7b50f49257e34285ab210e1c3c117895f141e42a62e880b7214f095412750a3a1461f423efc7df0e621aa634086a90c0a0c02843c7e1210d429680187d0a0a71a14829500f8d0a058c7f283030b1a403a851c7e10e623f92850c31d0d1a1a8a84fd0610b5142762d086230951421e3e89086a1370db42a3509981ba02f284bc22105f9425612a8334a1270e9c0444fdd8d1a423c18a8fdd04fa09fc8335091a08201a2847c68d0b4e08cc11a8fdaa11b153c2bb46cd8d9a1c12845c61d061d1ebe3d7858ea1131754357504fa09e1a82843d0710d21421633086aea0cb1a34313827d04fe419425547d38d1a05b425384a50b4e189c18b46c78d8e1f4a3c1c7e10f05420e2ea86b4a10319fc2da82550d2a41fe19a87938fa61f543a046c98d921e4a249c0fd0261123e2478085092541f6823870ea0f7088c12e5077a0ee41e651384e7141d41de82a8a3108e31a340b6903888d711c430d846aa0eb415c839c6810ca6171c35450718c6e287a34cc6370d3141be35c86b0a0db0864109853aa0d7148429281f48f571b343d5858ea0d3163c3e887e10f551e2636487888f0b1f543c25067878241961df8032a0c70ef41dc8032a0c3148c2928032a0bf1f643b2c7b50ec941762e186a2a0b71a0435450598a3e19042df853aa0af411c3ef4717816e37a2365c6cb0e2d41562708a0ea0a7099c1805051829e04a2827c6150945166e2ce859b094541360ad82fca09713ac50750498f06411e3f087d08e2b1ed438a5045818202fc013807d0255410e07a811883e7014c0f950418f661b52169c27b0c520404169503f867e0df2155c041042606dc0ee42a18542185c155503d80a608540f9503b857a0bea81cc427094903e607d80f90c5140de138830ea06b04a4334812aa06700fc0a98088a063153c1d09020a05f1914152502d836e076a815c2a50542191410f8576a0533f641c0902787360e741f34001801a000421e8356a043014c810502580a6085c0445023877616a2810c1f700620dfa80fc0550742022280ec5210d12197c314501b82ea05e415450198302061415446f78f9e1bda80ac2132029405e0ab81b2a02b014c0db81f6a027014c10a81f88eaf1f343ab5011881e0222807c60b093d403634385bf0c821a7a805c3ab011140262bd8697200f1f4436687310f6e0c042c5860c8af715ec2c0860d060240163dd87c70e69400e3f087309fdb146431e85b11fd9400616d83328a73147c29c4fff8cd218a27fec1c504a608fa7fdc68b077612a27fcc6870b860eec352861509511d1e36587469fef0d740194ff58c7216d43484ff38fc61cce3ea87329fe3098c1804fef8a323fb60e6852e9fd706b417283328f5b1a042e7822b0d520bde2c787e30faa1eb217ac2f701060bd27f4c62d0b661a427f3c63305ca19da7f2c68302c60c127f1c2550b9e0cc4354873f1fc31f843ef4fdf8b6a1a527eec4a90c4e0c527edc4a9085a10bc0194fd9868a0e0a7ebc6630d6d) (ReplayFast.packedGroup 6 0x474e33183230d6147462cf8316a39f08c47f251cd839a18f429651cb84c21eea8e4c6370d25471e321869ea38b160434b51c38c8a18a28e0c1cd050d46fe1aa852ea37b0cb48dc51bb863240da8dcc319234946de17086768d9702dc1d882510b1f1b2c2c751b5a26e0c528d9c6650c5146c63228538a35f18e434951ad812600ca8d5c149025146a60f2824ca34f19942aa51a584e20c42791c5d11e45468e05b85d1049d468604380830931426e316909aa33f099c181519d829e04ba84fc7250c1907e610b81f882e305c40b7830d213d466e0ac8499233302040d9519784aa0cc28cac15705f5464e13882a4a323461c3e8918fa0061e8a8c6c14b0251462e37386ce8aff15fc34b518986361a927eec16d1fb9461e31b9172a30b05b47fd51838f1a1cd28c0c42108854306138862888134304204517f8b5a18d434b517d813a03028bdc3bb094545e61a18360a2ef197c2eb86aea2eb0ca47df51738b6a1a428b8c7490ed945be876852aa2d73e0c22b8e70a0db02dc70345598aa615642c8906d22d607ca82bd0570d2106ee0dd81d8a2db1de43ed516b836e14ea8b4c33f06f5459e34890a50605459605b8df4a2c706c428a516183263a0a8afc0fd206945761ab875500d1456e18e832886bf17041af8538a28b16fc8a251598d8e1f0a8abc0fd029a04a28aac15b0931454e317855f0ce9454618c8314a29f026c060514d8abe3f7e2d78fdea2971bfc1ab5149863a0c928a3c11f0dde1b128a2c6410a71450e04d9098a283026c05e50e98b2a1a72864c52b2173110c3bc879ea13712f4845c5b30d2d41be06f80bea09f170c34e50458c8216fc34e502984360782804c0fd02513fc6318847d0ce53f8e21384a29fbf0d542954fdb81ba02fa791c22b0f1d1f8619f837e8fab157c33947cf88f219ca255c68d09551f3633f90e88f8f087417c47c58cfe402205dc04f017515f63458fda8af715f42bd47bf8d023f8a3dec65921351ede345904e8f6b1a2484547b380aa40a23d8c6891e451ebe3428ff08f53088486447a38d0a42e23cdc67f1fbd1e6602890448f2b1a24837400187220002182c685060914ae28c852a821f00dc08745478a36151a0e7c039039d0d5e01d835686b300ec1ac40ab806a02aa08fc049023d044e01b81128173011c05c41e78096079a1adc03b06b507a602581e8822300dc0884371809a0dc21b9c04d06e50dbe026836e86eb01341ba47078faa1c1a3b9c7d50ee51e463ea87988daf1f8436b476f8fc21e8a00ac7b300291d4e3d987528df71ecc37d46df8f661b7a3aec7b30edd1d6e3d9875c8ea31efc3a847018f7e1c02374c7bf0dd11d263df875a8e4b1d24392470d8e921c3219ec79506791de63ca87788ecf1e543b3478f8f6a1eba3c6c7c70f891c7e3e3871e8eeb1f1c3ba47818f8e1e6a39ec73d0f1d1d5639e87548ee31cf43c047618e7a1dc23a7c73d0ec11d2e3c887a88e071e4438146fd8f221bf2136c7cf04d91c663e7878c8dff1f3c3a746c38f9a1b0a36cc7cd0dfd18363de860c8daf1edc306458f8f62163a19ec74b067909b638c826c80d31b6403446d18dae01a2367c6d100d11b163678068802b1b1400a43018d0a0c02181c68506050c1e34283068d2f19fc34b46958cfe1a527f4c67f1fd1127e341849e8a5b1464296452f8a3214ba1a2c055068944a60279128a0a301448285099809e4262766c5211d9944562de9114a16f015485b50838d12420a844c689211142163449084a06b014481a513f842607ca836c51f20d9410e01f9042a07f015481f449380a2124a82ec68720b940e63459038a06f1a3481b502d842640b2818c219206107d602981f483ef014c0fb41fb80a607ea1bfc05506fd0e0e02a838286fb01541be437b80aa0dea1c0c05507013f6602a8fd88d671a2435946b18d121ac235ac6890d691abe34486ae8d6f1a2435b4fd78d123f5a0fcc05303f1076e02081da894f1a2c25344a58d16129218bc68d062d128e34584a289531a2c25446a18d0e1a820e1c52503850d2e291834a8183013c060455b8a42156a095c051025504b6028812c82630144098412f80a204ba05fc04f017d02f602780bc816300f40584119807e0462094c051025114ee28f853a8a7f147c29f45598a4215622abc5210aad155629085548aa714842a941d9808207620f0c04103c1077602081dc83bf01040ef436380860d8a1b0c04306c10d9e021836686cb010c1b2436980860da2187c68d061d0c46346831086271a3418943158d1a0c527fac67f1fe914f628f853c8a83147c2a046a58d0e1a92351c6870d451a7e343869e8d3b1a1c34e512b809e44aa893c67f224d448633f9120a13b1a2c84e506b80a641aa361c6c3002902ee05d809d013e16a289ec069021e1b9c368513b86fe148c1a38628a27318a40839132a26f168c11a82330c5244d6214842b006544ce2d19132a1c7050401d90e2a26716840529060a2633c7479682af1cc544be76c8f6d065e3d0a896c19103160254058512b81be44a21a2c34506f944a604f80bca24f1a0c3428ad4a24b13ac2748b5889570eec255830d0b51448e2d881cd047d4486341868117e1447e02a846aa23b447426984c916c544765b584df17b543e6028805305ad1cee39d874921f1152628d85cb0cb615223efc2310fbd15260f285488fbf)) (q (ReplayFast.packedGroup 6 0xe6c02b405b8096379441082831bbe0aac2998e170ce2234202bd0431b4206fc0268e0d067e015c8184005837e0134706834708c2384c810924d1b420014704833f2062191402bc5310a6e385a002d24d1b4240840268e0d068e1184709844d0096379421e87eb000a208402b88c50a4e0aac6ef8283250e37d202bc05109ee13d46ec8e11029603a40449025042637d41418dde800b10f42268007000a015c02d828102261bac37687530ee20d5c24183c509da13dc27a8dd91c2203a420e524da0420134706834708c2384c0df804b1bca410c14f82990c8a377c6fa90311c12248470b908d84324232490c6710a522482818c33f06c940860268e0d068e1184709844d009637941bc83a1073a0e6c80a8e171c2238246ef84f50a52231421c8e14918b001c02b805b09060d64417c7530efd0d1e0258de5009a38348188e17068e384c4178085010e0e6c0968e0901ea368421e88d10ce20bec6fa482f868e384c0268e0d009637948188e17026206fc01780f51b4214dc32283651c1210f446888c50ce214a46fa82971bbd14de0df804b1bca4a1c6fa867111a220bc21e82831c12377c29b8364868f0134706814f068d06fe0268e0d037e314e0a7846788c20d1e1cf8494858f15440fb41bf837e37640a5804b1bca01347068c5318a20b1c1a38551251e04a21a3c04b1bca01347068c5318a24634017802d01fe07dc232808706fd0b1e0df8dd90296012c6f2804d1c1a314c62882c9059e0b1c15f82d308ca04aa0dfc04b1bca01347068c5318a206fc232834708ce0b247034467809a383462881bf18a6012c6f28551251e04c4232c46508ce18a20dfc04b1bca408416381bf249a48146fa524d865e40f46f45021842a085c6f4832f1be92396373810e868f384c0258de5009a38346298c510fc238241a390152062377c29f8e170a522314472847912410d1e1a382c9059e0afc169812a868f0214041837f20420d1c167924ca5d7085c0fb50438292410a974c1b703b10c3e13e8233061d4b9e2a0821f0a714b9607180eb07d54b8e06d9140a5c30eec25350658c4e419296fc3231fad4ad61aa92b4a5bb08940ab82fca5b71ae495f51c7843a078284fc5bb0636471a2fbc1cd213d17d62fb85910be94b662de84130bd91ef628d87bca5af052c09552d5a092127a969d1590ce54b462a3867306d611d423452cf832e3a5a832c4a907824192966c42708d14b2e3638690a53b16c417281cd25394b2610d825ca58f03ac12e52c5a0b6161c18044358e3e1e343dd8289086a19da961c2e522094b0613b830e9fdf0d547f752bf8baa421295ec3cd04814aee3388442a5731eac38251f9a3f2416a84fd23104c2427a95bd17906c20cfc2344787a1da1e1a95ac52b07b24ace3b3879ea563087c0f052af874e0da2956c2610dad4aae17090ff255343cc19852a78d12198c952c26f0c514a8e1178300a543199c314529f8a5e0d341f7529d8a5a19d43c8c7910f8545be8b787c8a537056494cc0e903654a5e13a811505494a560b69293884e3fea34cc4bb0d314a461629050a51f040407f8628a51b032c05586dd0e920fdc1b7524f829e493a1f8c43d01de044a1f4c3f10b2a0fa2945c27d04660c52935c387067604449358356a513000c0555287829a085c15f82f8a50b00d406886c4a507152c22f837ea503165c2d383ec80030004055527f875a15dc2a085b90aed49f632285408deb1d3c37a527b887a0cec1ab527982120a0c21e82a7143549de2eb86b6a4eb0d5c3aa86e0a4e7021c8fd5271810e020c248526982b206ca8ccc159233249a2937c5910b3a0fb2936c085036549ae3aa86eca4d3056424b5267a006499639f8332a4c70e3436952618c721a4292fc6430d4949760a080ef08ae047a92dc27b04ea0be2915c0d9245549660818628a4af037c05e525581de0442929c21f005a03e414f92518a660772927c461025549361638628a4970e1424c52498a6a0d92923c0f1022149163738110a487002405551e1a3c202aa005c283021e1bac36f86fb0156002c0e740b9811a02e2920c53106c948fe04980d901791aa67f090030d5148f6312861905a948ee34292390f1e1cdc3f386a8a47318043049237a0b63fce7f98300a46b086c0ee5233843a076a918c26105b60a1a917c63709761a4a849c043212548b684880690de61d3c08f801106dd48ae04980b0a45348a45cd84b1172148a625d84b517ad489e213846c8ee71dcc3e152259f4613e476a52238af2416a910c6d70f81487e13387c4a3d347a4198521da1ce14aa90dc6750c0a0c0290cc2bd05723b3290bc15305220bf290ac3951ab5484e0a982a8a423147c29183eb07360d92907cd4b19c215146b0520d8876044237ec6fd0da1482e15d812ea41301fc03e82fca40f0aec902c14d05f5480e9018a450c7e2eb2901c6310c66288a900d13508d947fe118824ea3fb024c05e51fb810a0bea3f0c39b0fc147e63c687e4a3ef037412e51f5808600f41f551f38d1a09dc7ff51f1829604ba8f7c0db017d47b638f8288a3d7190c18d82710d3e165c18a51e98e0e1d028f3c62d0d250c4e18883130c3a167c35851e584ee0c8c18851e38b5e46fa8f0c6df0dd50c0e1318302a3bf0ecc1ee51d9823a19748ec51dd8b661a528edc0fd0255476616d91d784c20aca8eac22b2345) (ReplayFast.packedGroup 6 0xbc9028667058219a478e82051e824e5c79e939b1e72115c08f86f10dce1bfc9ce8281052a387c1f8939fa4923cda9cec06703fa00b40ee85270a6a3cdc19d8359087a387c0a9935aa7370e841bf5205a40a3d0410293999e3a0ae479a539581b602f2902d39524094e5e0ad9396a72b33ac67692531c3e0ab40178281051a0bc421592491e6e4e5479e9397875a12529cac2c31cc6018c01783f10dca1bbc92e8f3927130e841bd520599d633b413d82c31cc607f401681dd0a6618a40828e93240a055c9b2c1931d7948160fe82fc858707f46758ced240a4d9479682bf05863c7410281ff1e82494477c5365a40a4e246758ced040608241088f1d1df23d041679394a40b07f49b28f2d029a48129c9c02100320e8c863536581ea387c03181fd01da00b401782030412084478e8ef91e8207dc2a78f3924923cdc9c98085029e052c79e8ebd087a49ac1e29364a72708447a081fd005a080c78e81f70a9e3ce401782091df233ac676854d251e0aac9248f3706760a042a180f51c3e019c03180ed27263cf421e81130dca1d5c1b9844d025d4e4e01782091df208447a092491e6e0eb49c98494a72b0aac947539383fa11349c98f2d240b481417c539381ea387c033806303fa03b40168ceb19da080c10482111e3a3be47a081f70a9e15342a18f39251e0cec155837305024e464728758a713481479682031e3a0b2479a50e3836613b48715205a40a3d049c481fd19d633b49c882bf0cce3c7492881ff1df14e460a681fd05f548160fe820504223c7479682bf24094e260fe802d27123d0410282111e3a4c7c7965389850203d470f806700c607f40768ceb19da4e2494786450aee0e841d583ad074e3ce479d8f3d1e6e10f408986eb0ea649ec9c7c3cf1e7d4e369c1938b817a379a9c4c0f501fe07f430782a5029a0b0c17d5251820200b4947828d24a14e1e0fb8f1ca6cb0504017938101da0444376877100ce4e1c2418489089a0ba4796837b1e72115c73180fd029a4d94749538789da140479d841d01be4e166f393838332065473180fd1d254e0621e937f86c23cda8e1c26f23854df60178339025611341b7537b867e0e6c1b04091811a02446be937982ee3a4a9bac0d107a202aa004c4fb09061df436d86e726ea387c99d81111d2600240bb8d7d01a24dde1e980aaa6eb06040ba8d7d1d264dce06883d326e3023c05553598eda1dac3a486db26b24dbe1c4836ea6db0894044536b842e0bca9b4c1a51bcd4d9e947812aa6cb064c731920b1e694d8e16282cd0c514d8607a812a856b0af415a8628a6bf08647a0535d8a123d0a9adc22505f94d6600680aaa6af080c0ff8f2d052a3be2931c04d24c50a5e00c802101110a3614b828d0c514d561c483f5080d4d4e1ea80aaa6a301f40408498a69f013419d915c813308942bb4097812e02642d45249874e4922974c21325d11b5601b86d4a69b00dc0a083950da94d2e19d854506e14d260a791daa68f00f40708088a1bf18b434850dd845e1aa286ad0dd21aa437c25d84bd1601437686e90d4a68b03c49a1c44124d54d0621e86e502210f8607283e1013202c2122c0f10506043a11ec23d0b020912155c53305554cfe38181e6a67b020403f83650062077299dc0f1028210ec872c11121ca120a99cc0fd20a106d60ff81b5039d4cde112821d0a754cd620e93338b7a0fba8b4c39b22d1402e075900a98cf00ec1c8909098bb31742a28c66a663115c644532f99d60cbc682532d81364182995c05100a648f2994c0c7188d4c9e62c81411969232e039806f0931231e28f852111a6231c2af88caa64b246c839892ea647056c98cc3a909314c5698a8d45071e356a870d31921c2333a990c145027a31aa98fc2bf03ed48d628f852524694c760aa8498a637035c0648c46a4270bd490982faa633082c1028cbca62f00ec01c8cc4a62b0e5c1c98d3ea627033406a8c26970b2e145c353119ab614046b0530fa61e33f41008ce4a61f083c1028cd2a61b056c1cf8498a617319c22b8c54a613021404382fca60f0fd42288b3ea60b142c34e530396122c1c2af8b04a6030b844f152ff8a3e14841128577010a0bf26d0c51f0a4a368297ed0030e354bee6488c8d0506315a97cc529195d4bde3a986f2a5eb05349794b858a3e14845c2855f17054bce30c86230a42148c1be846ea5e3110450d52ef9ad64bb66b186711a4141069438cb7208232d2943d2870a0213fc6af52879ab213f46aa50c98b5e0d54864524d9a8e10f46b150878a3e148c1b245498cb615240f29086a1e7358c6ae8501197543661d18362a11b0abc639504189f632ca3f5c03f0fd540866678c6f0506347270bcd1d065e33f2704ccc10a5234326f2ccb71a320cbc67d4ddf89d62d426d0c21d03b933fe31e8529050d248635390db21b123466548ca305063162462ccbb1a420cbc67f4821842a07d23f5c0f7012a41823adc6b9211114de32086a4868f05ac0b38032853f43cc19a41bf87424232002c049000a36d202dd0410905015e3ad877e800b012c6f2804d1c1a06fc00282bf1bea015c3228c531c260a7c1d0839b1c2e016c704429f8c8a012c6f2804d1c1a40c4704908d1c2e016e338892111a2377c21e829f1b41015e0268e0d00ae314c7094057a08636840258de5000a0afc6fa81bf009a383402d843d1c12))) (q (q (ReplayFast.packedGroup 6 0x490479b80b51cc604d4950808901861b541c7828c816b0eb4033806301da008400c814f0112030c05a86d5070e314c79c40b581fa3a4c0478019075a00840a7808900ca04f409f8ebd1e5a07a405a80db272e3cec6f3844d08c23ce419d928c8533387c6758ced053204d40a0813f1cc63cf4796874d251d0a666be8299018647860628de7205f009c05e42999afa002c0768e1f00ce018c01786d5070a0a641e2902f07224dfa817ce1f1afa002c14c83c500ce03b403186d5070a00bc79e937f070a00bc6758ced070e0e3c79c8f3b250607a49478ebd0a97066c731429980ce03b403186d5070a044437586df004e00bc6758ced01560034047808d1d26379c07e81050206398c31482991e7a4a0c79c838924ae3cea14cc0ed00c61b541c28111006e00bc14c8f390a960df2005ce1f00163cf42a7c43b1e7d019e024854f1cc5002e70f802f075a3cfc2208f3724820d941b08527078a0eb40338ef91c3e018c0768ceb19da40bc731813523c205640ad8ebd1e5a033400551e19c3e33b467583ad205e398c09a83c500ce3be40138021003200b414b84950932030c89a84151e7648b4314810324b63a4c796808f23c20912916c44d1c3e398c09a804900ce00dc031802d0c3a117c332866905523ce40fb93ad071244c41fa922ca05f053c94786f588c6125216ec3ad26ad0a661c586f481670fdc9c540679c3e019c017924924a63cda033ce1f00ce398c817854f05ba3af40a580b300c603b4010801905321b5479b80c30112407c1d58f391e764e3c935502f99d633b40a0813f1e7a3cb4928874d88c64e5a2a7c02d005e0134025874d1e723c7409383a10a9e0dfa815c04d0da91d36026804b1e72154478e43f181aa04f403180ed004e10f436a804727150b760338e63059703f40cb8e928167019c731802f070a0b2c79c82991e6e0e4479e846106f5019e0338f3907420a6479b80b307220e3c79e828d9e7649140f4c15901d20a5a059c0671e720e8470f8135006e00b401780b3250607a403e828d03b2076c13a902e851b009c0108019005a33ac67682dd272e0ab489a828d05f107a600c92a1203d02ce0168f3d0166076205ac07d268e03a46be83d11e7502ce05985330a4e387c0338f3905323cdc21e8135009200dc031802700320a0413a83f1054a1bac3a9909106b6030c1e2901f0162055c6be80cd1d7902ce0338f3905323cdc1d08e1f026a012408d803700c600b40ee828104ea0fc437286eb0db2424406180b520560a942a1854f0c2a3c74898810703d202cc9d240b5805a07741d0802f19d633b42bb854b051a10ac1bd40679c3e00bc16580671e7a02d49cf435981a23cea05ac457026a012401b8063004e00b419d843d0dea0fc414081dd0a4e0d643a686ff0eae02d436746f588ae012403180270dca1bac3ab9091016b0dbc06180b52715019e16580671c3e0eb414c8f3725ee0ab408d8021003200b406186f501114bde19d82ad026a012408d803700c600b4362875725ee4e440fb82fb22614e461d6854306e6113424a52f7855a046c37ac15b03e644c2165c38705323cda033ce1f026a012401b806300ce3cf41d682991e6e0cec37a80690eaa0b2c293835924a7110479f46f5804e008400c80c30112056475e80c727150b761d6804900c603b40ad8297272e030c2269146859700b40ed42c3823e1bd41b94299805e4922033c02d005e4e7c92e86f10dce04d497b83f10a4e0a040ee4063805a07f403382c31cc60a64796820904223be47a0806307420eb41d38f391e7a3cdc1658e1f27320a0416e81dd0a4e4bda165c2991e5a08447a082091df2080c78e81fd005a33ac67682ca80c70a6479682111e82082477c82031e3a07f40168ceb19da018c165d2530a9a07dc1658f34a5ef10f419d925d25ee0d62031c06305323cb41048ef9005a07f40ec535782b24d1a031c02f05323cb41048ef904223d049248f371c3e080c78e82c31cc6019c03180ed050209d481585430a9e3ce419d93991e7a4d5c226939106e54d5e24a92a182b249160cd8ebc890b00b40f981f504f64a82163c485248a1df2160c5350aed0a6616082c31cc607f401782c71e724eac140827527460a6470f93af0552492479b935727330cec033806327320fc421e85270dd61d4c1ac53af8532387c9d193ab05020b1c79c82c10586398c0fe802f0c8a481479b939926af4e7479e4299a7464eac13a82c103fa00b46758ced01f60a649ab86291e3a15340fb539988ae019c03183f1087a1b9437586ed0eae1d4c3b8939909054e8e01682c1274520be4178482a75b056c17c53ab85820bd29d1c1fd1e8208140f98f1ca1c7438c75e53a1833e379a2a8c54f03ed0b1e16082c31cc607f40168ceb19da4e8479e93a3058e387c8ca82f505f63af41408275055202149d58f41040a3c740fb85510c5204140c98e92a7570b0c731806700c600bc9248f37087a0fc43768771275606b424153ab805e11341bd42c7858207f40168ceb19da054c07c82f926ae0b1c78e53a98a024e9e79d839d06f54e8e16093a305e94e968a08de6a74718543078ceb19da0a343228ef903fe082c78e81bf1e814e8616081fd273b056c17d539980ce07f419d836f06e60d5c2a184050aee0eac79d42c185823be40ff9398a40b0e9c1b242c1855a0b0c731806301da) (ReplayFast.packedGroup 6 0x113404180b5092a3cf2082c10524b102d6005844d0012021c01784570aa102ce1e98013811a02d2005c00b1e5a004c0598ebd001201fc80b850b1e85002e00582d903563cf409d811b001203b42a781110dca1bbc08f81e9226219c49af41e985b206ac79e813b02360024076811f226208647a0839905f106ae0598ebd0026141c0048123810601fc0d940b5818a02aa009c0b31d7a3cec009813b1e7a0024043808326ba1262048c5c10a75004e009800b9c3e03dc749800900fe002a009c1e90025018e1fa936e802700dc024800900c603b40098091042e084c10c8f2d1df23d0414183972279004e00986f2812300dc024811b0012018c076811f012244c436e82250da60e5c7a04013806e018c0099091016a3cda048c0b31d7a002403f8027017a379c0cf80911d2605dc6be93771e7d02d60048087005e0e5c1c48f411e720df42b692048167002403f80272719004e01d838f2121002600480f701ea3a4c731801326c9019e1d4808880cb0e7c044401380120544009829701ee3a4c07a8e6301b64e82009c00901ea398c04080f71d26002e013819f2715002603180ed0042006470f800b1e82004c0328f3d0732019c00480b3029602d479d80e92726022479b839d087a40ac79c40b59c3e019479e854f00ce02cc0a5800900163d040328f3d0732004c70f806301da008400c86d50222013402380070dd63ce46f3875301b602241cd8f37271e0d5a059c06705963af2004c0651e7a387c2a780c300ce008400c80090112052c75e80c7019a06aa004c0b31e72002c0328f3d002602d42288008816b02140598f390186019c0058f4100ca3cf41cc80131c3e03b4013802d07463cdc19d93410eae02d41b98545051a3c7405e82bf1bce3cb4063867121c502d60328f3d0166114479c40099e823cf41cc8f3b01aa3af40048f3e8167030c03380651e7a387c013854f016a048c14b839d1e7602f405940b58026387c07681110186019c0058f4100ca3cf41cc80130042006401786ed0ee202d479b839b011205340a58f2d1d7a19c49d48488816b030c0058f4100ca3cf41cc8e1f005e02d475e83f1274d02d603380c302960a6414b406780163d040328f3d0732004c70f806301da00bc731804900ce3cdc21e86d5016a113422b8f3906f60a661ce8f3b03d3034406581ab9afa48fc6f340b582221bb43b886e50dde0e64163811f090619c415681ab1e5a465475e40679cc601240058f4100ca3cf41cc80131c3e00dc031829903d23af42a780b500cd0d6614082f4853300bc22684571e720e6c1bd41e980163d040328f3d0732004c70f80ed00420a6479c839b03d235f49a38f3f02ae10ec7968671058d07a614c8f390736398c024800b1e82019479e83990026387c01b806301da00bc1ac8f2d02ae0a5c06180db0d9e1b546f386db03d10d661cc80ed0ce20be62a782c68533398c0328f3d0026387c076829924ba1bc4373854f02210a6670f800b1e82004c0328f3d1cc601241cc803700c600b4156828d053235f491f8de705f23cec1fb80cb06ea1d3c03442f9805e0b761d183e506c10a6601682ad03e60ab4731804900163d040328f3d0732004c70f803700c603b4898853127260bcc79d828101a244f2146c5430a8a4e1a0f4d381011a03661e280aa816b0354280805a8167032c6f340679e76009c9c192571bcd01960328ebd0a96019407e818a80cb02cc79c80651cc601240058f41016a3cec1cb81590026018c22c83f500ce0e9479b833b06de1d5c9428d7d03424de2033c0210032019a059c0651cc605640108019073e019e04480db26d101960ac80210032019479c839f08c202240d8849080cb03f4749800b1e8202d479d81590026387c01b80630042006401780651e6e0e949a380891afa030c04792630dba02ac1e2836080cb03f4749938f268a3cfa009ce1f0266019409e8135028204fc75e8e631e7a3cb407e8e93002635f404780b31e6e119c79c833b00ce3cec05ac3a903d102ce0178ceb19da0e9437a928f06ca1254322812705f1019e1e893750dba1d4403340139c3e04d4731813f1e5a050479e813d1d7a0194099800b1e82009c010802d01c24d1c1cf83a507523ce479b8f3b067602cc9c780130eb21bfc033d25306ad004e19d934b06e23c742a1931e8017387c010800b002604f40a08ebd05ba3cf2009c00b004200640098f3d075a0b7475e8067011203649c2406780420b7475e814f0a95004e00580671c3e018c07680190a9e044437286eb0db21d4c1468359078a02d479b839118ce49ec1ad83571e72149c00983a1203e06fc2bb8f1d0a86079c14c85318296055c89843598016387c033854f051a009c05842999d7a031c8fe8de6851b018c07680c301ca4d3479d40b581da153c08886ed0ee2019c031802107ca3cfc79d934d072a13ec06180d50906424c75e844d0296398c22b91691e71002e70f80671afa002c14c80b51e7a05041ac80ed00c600bc146853123c21b541c5855186f63ce21acc06301da0e141d583590da914c62268d7d001603b470f8299016a3cf40a081110dca1bbc30b86150c1e0a3414b81231cc6041c08f846f055a00b48a085511bce44c49c181571d790a36076814102221bac0338063005e030c9a68c671e763cdc298841706c502d6033806301da008400c802f075a)) (q (ReplayFast.packedGroup 6 0x490459e53eb9d9a4fa60f89358a41b1af49d993d325562a7a3cec5b70c6207341aa920d0f3a14ba9f3c6310e3e1e3421a82890cee10ec68b53e5884e18a29f1c6450b7214ec0ea9358a7c317243d553df8f06400c80751df8966477a9eec52b0f2e43b480193db8f920c143e7815d20722f4a9ecc6bf148d4f5e35f93d58d7a09544eb53d38d7e2baa9e8c27b00651f3e31887cea22f08bc11f911724194f3e0ca8334a71f18c49c753cda4fa0d3422353cb8b864972223c6310a760a9c2ae8109088d1f3e32787ce9b0f361c1e78d848ee71c2c12044478ee6111a9e4c70d0481196632c87baa78f175c32f8554a75f03dc08c44358c6210d2715c3a506c138a625993ae9c4f38a47138e2a9cbf0ed424f4dd79bae069472f53c583360cca920c22f0846058c25983b324823f929e0d27d278214ea9e1c40f06c94f061d383609f0f00bc0b94d899f0e0f446c450238b7a408a3c3c4b30f0d4efe9db9096a39719448e553bda6f614f29d9c6bf0d7a4ecc52389d7182208ac12a82e506621d1438a93bba3462dfa9dcc6651d994ede041807d04b94ed607180b0a7671af435f831912aa25447ee8f7997e239762708b7e9cb716dc3c74e59844209726e6cdcd034a396272ace5b034a374a6e4cdc9034a3952729c0fd053138a6715843b08823de270ccdd5034a39726d4c19b033a36a26d3cda71c31389e71384391c51386672981a51b8d369e0cd819d1b4d367670c81a51b3935d66b781a51ae92a6e03f807d05f5279e4f38a4305b62a6a4f3c2e113cd4ec625284a70c4e169c18a4e3b888238ea3c3c63b06aa1e1c9d7c4230766127a9d6c6d70f2d1e1e3c3852ea7570a64094811705494ea62ce83e686830d041b353a784420bea9d2c4e114254e8e1a683e6a7430644071912c9fef170429c8ff70a754e7e0ea8032a7330d041b05397865a0c4229fc0690ec2101a1cdc53b0a7e0e6c19f85c106c14e4e59d82e514054e4651a82e517dd4e3e32784790ced4e362ae81c50a754e1e9c38a4505b62a729c5c15502313e060a7812a9cdb39b422c8f809c573e2c715843d1ef54e1e17282e113d14e16211849e8ee71dcc3394349869210c29c1cbef16fa13645e85381863a0dc22a6d2e90a9a14ea9bfd2c10b3e3f5a9bcc4791f150b2e1e982ca93cf0b944f34ff783aa3fda9bbc1e50e570ac412687150e554dbe0a6812aa6d3453c060809d06294d96156811d1cf647c424987991db23a8c0ca8dfea6c3174412a822b0b1d161e32b8fe12006416c2c3905282e30eec2de8170a6bf446c3e890031fc218d42d69167060a18142c3905aa6bb16b431a852ca0cf189c13a90670951488e325862d0e821cfc3638fe124461a429acd34d068e1294253842f26af0f04019534f83e2070a9a6c42d077e128a916c65124594d2e0208079007e01dc17d82a0a023484c1514415882a404294ed29d0d21163e1da858f23454d0694581daa63f073493d92fd24194bde366927aa58709541159122a573474c2cf9244a54308c488d929da14a414a948c6910fa2400c32b90530b0e415a863c7d10b0e431a946c42722f51ede35185950f6d4a1695c8240a5071c343ee5057a0ae416a869c41921a549fe93090a50f5d49ee13192a2a4ef0b7c32886748d97174436551b58d1a46d20b8c68d02e10bde34082f68de70e4437942cb81a20b2a163c141058d498e1c3934ea4bf18f494e51378d1a44da89dc0552275150e31b8542890b41ac2425239844a49fa2c1c583247148462e1921098a70e6462946f580a21bd2122c13f0489470e28f91c2a2a719348a9451d874a125219ec51d06790b0610f82c0a4bb0c7c92f525b82924d823dec5c90f7903fe07f92908173031405c52598436076a905c14d24151e562ea87948f63198c3d84005808e0012818c39b206149561d29086a4a7197c93b5251873a0d1289fc1b7227d40fe1cd903ea05b010481642f78a360bdc839524586464b023a9c2750ea5490639c8789093d48b61708674a41b18cc96151e18d7240328d8c715234543960a090e4a3034aa43d750e3a15a1f7434950c7a0060c021afc57306bd43069bd8552a17b16d42d88b9f173242f435c8b9d1742192c1b8831f063a286456082630af142f62d88b990b6a41145cf45798af2160491b50938cce156a815c3ad0931407e11090bca0170d8c01580b09e83086c0ec4f3b857240f2048c36101220d9279cc3a909293cde2e186a485830e9c160405788a213d479b805709053cde22883f506dd3c76024813b0da53a4e0ec91b103b5398e043808104b9387e029803303e204a26bec0df228133b607881412419314e0a386710911001e01d87510da6001c1ab482f8446402a3acc0a3014216a23a9c27300651d3601881da82df05bc01946ff8b660ecc25b83d88deb052c86346f3905e0d5a36cc68d21811546172911b22b2454a2a7c16902ca41822a5c0dd0175150e25f91808a6f0ec41ec45318a461484311861908d2119e1ce837c87e30fc45ad84e1176d0fc627384dd16c90dee35086a30c86257a1b8c5bf0a6d0d6e2de82230bd2424c1f342f9826a4952165d35507ea4d6214cc14d057604a2146d0910efe121a0f4c6db26e106ae2dc853a822319c41418a1e816b00bc1bd400b8a522e0a004c00b1cc603f4749800900fe009c05e81a31bcd002e0058009010e) (ReplayFast.packedGroup 6 0x1dcc3ec51d581221af431b91730fb21f7438587150e8e4aec12a833105ca475295dc0910b6a09541158241014e093c35e8335034e09b48d18aba84db05b418c818c849f1af495d8091049e18dc8b987d104da27029c8c673087214aa136c2310e1e09b295dc09127f6093a940c1270856041a921cfdf06aa4aea7fec5b90be23a867fe853a9cbf11e43e79409088519ae2af8b368b1b1dd431b867f0a323f7c1aa87bb0cd6110a127c0910c6e093c35e91730fb21c544e0822b04db09548d18b64849f093c35e84e11575093e127826c8b1319a489b424f81221af42c48637096a1a4c3ee8747049e1634380866f92c20b944ea458d8662095427089a0849f1f443c18423096a127c72f858d0b0a284c5be89a105ca093a2c4c423012212d42de8413078a18dc276828106321a4c7d287d70eea1624a088ea10b4e08d494083e7015e0d3405e8443089237f41ca814101e2032c206810f0dd21db22c4c7d10f061f5c3ba8423096a18dc0ae849f075e0fb41f38177069a143c23a844284db1af4048900704da16249c986370d261f743a3941f0661162613680910d7a401c31b85b30d2e1f743a385890cdd29460a690968cdf4e44a0e458981221af4803826d01221af431b85b30d2e1f443c1866f0b122752337c6370b661a5c3e887830fba1d1ca0282e512c216269ea908084db162413782ad01221af48038a5116762ab459383190846264c12a822b0b6a18dc8b987d90e1608fc0e282410fba1d1c3eb8775111e222c140867f21020cc4066820905b20bac15182a10c8a042459a8449088a14640e383910cde1b4c36787bb0dba490c1364a51812218dc35e90070b661a5c3ee87470fae1dd43ec870b21da16241378a5117de2b5c18c89c10456095411f8331038a0b6415182a10c8a04245f28fdf06aa19c42254a5181221af480386370b661a5c3e887830fba1d1c27093d5212a26822c4c6bd14a24e1c04890070c6e19fc34987d70fa21f7439487830e8e0ccca138b3b164e2974501865127b209842c482b303264e12a13c0910d7a4e1c31b86930fba1d1c19987d10f060bd4a1393d5150d509e04886370d261f5c35e867f284e2fbc51a8d1727b1509e0488637280e1a4aa12d37b0a71507e12a899294a3024435e90070c6e507c5748ad7155a29442d982e1280e1a5aa0fc6bd283e508e593942189c22bf2a0fc0910c6e1af480386930fba1d1c3e88783063209c49cb815d1c522fbc54382e1283b0cc49e1c2551381401e25f84b5164d19761f693c307dd15ee33f82670cba15ec8038690a0cf419ca0dc5a10c51419e1399066a8331d4c314541788421962a0ac58b0c120c02a09c03d007e06229c2c4b5270947564b091d5142550461389150a81f0e5c369540d8c2a12a2a05c3550a6d50262ae834d0a71501e3ee87470fa21e0ca02d3d50665500e970815d28031e8c9ffd0a522e547fe1d8878e8e03065c840424b832a0ba405591ff04961b742e5870103cd4ff69fe93ed0b02437a9fec63705c21944133905327da1cd486f878d0af610cc33b53fb8c6e4fe625a93e3a7c61a4a9fbc5d10f1d4fd69f792e0a7e7071411f53f180a601542ad53ef82ba1e8a9f6c7dd0e8e1f4480187d70e523d3e170865104ce467c7a78332a7d71a449f1c7d1201f400c3c184b5201d487e328921ea7bb1f5c34953db84aa4752127c255049d397e2118e5ea7b319449ec43db8b660ecc1ed53d984c210d29ebd0cf080d4f560cb8e28a7a706dc16a53c986323f729ddc66125994ece0b692e0a6ff05b49d847e18fc21f5a95ec4791ee14ace1978ee0a43703c408751d1806e00ec224424f8fba1d1c3ec8715066e0674127500584ee0c8c8e892de9fef0b941984f5586464dfa7a2c19706651f8613093e681231af404886bf18211c8e1178fe48cb3146c32c44478ef21c8a1e3c68504ce43fc32e900481231afc35e93b327a602447a2435f84620c1214bc64506bd04862d890ed0e164834120834d014e0fa2048d3d5078e1af42de841327664f4c4eb92ab153e09bc7fb83bb251a0f9c1f68bd3069a02bc210864f08f204842ae80910bb6396412e82150436111c60490310abe155c6074121a51a2f4c23c864f08420eec1f680a707ce0d349558a9f04de08c43428631052e4af416c870b024208f460481c5088f1914223409197a616f44aa89510be2174c60787e101222dfc604836d0abe3d527fbc6bd1ef104868768519024248341d793a2852f08c419887430e821e34399921a824316c47918b7e812302b4057826f0c8a0d7c1ae80911fee07540eb811500120a5c0fa817f051e048416a861b020d48362d8852a9eb343fc8c1922c9e9f064c1594f4ba566477a1e3c6bf0d7a4ecc9e983c71e8b4f6417293d72302275a1e3c6bd167a16dc9d993d3045e4f5c90689d7078e17842f393ed17e23d1460486450a76071411f87050e1e4eea7a2c5e7167a18c41aa93dd12aa25442af8c0f0cce4faa1e3d3b30d7a4f4c4eb8b3d0b6e08bc9eb920d0d0a4fbc5f88f4518123d2c2ae85e50ad6303c28d85cb257a1c2c3c78f4f04820f1c7ac52bd8e6e4f6a7a7c5b70e164af43c74f4b92aa25449f14f45967a16dc318852706aa3d142ae85e5255e14ac7a78f510f420f4c9e44f459e8a303c2af832b1e953d162e986670aa64dec1958f44a7df4ecc35e93d327db)))) (q (q (q (ReplayFast.packedGroup 6 0x51faa40ca3d063a0dc45fb89c923d34b0c12a91e89e8b1964306cae1147a47d44e443038c961a0418144358e6a10d22c5c5830c1a1eec85684358fca4b12181c2e504c60c0c21a85838b16160a181c2e50e6a1d0c7a28302a8ff1964a3dd47b28fb13ac2718b5ca8f72f742708b6c933317344cc50e3a1c61ebaa3ccdff033a3b62a3bc25d015e0fa2a3ac5b520ad51ce1d39086a23b44746005471959e138c570546f874a1262a36c61508e551ae236846b08520df2a34c21504b9519e28d83b527c151960d18dfe9ff30c740b68ff8a8c727cca138a4a8f731a1433782f50c62108423c864f271e34443e194090f72098c4f1545f8f864e3aa2ec31d1fb950ee33086b2a66b128c30d86b6a39728ec8e58a8ca2330c6495c4c8388f226b2470c631287645ca32cc6590baa4cd488c83bb11c216f43448c83209e1a8c82286130c2a0c74a2e4d37806208da641c90d121e2b7c0b6908f213a408a32ccc832232175499a9085091e23843188d37084211e432c82f50cde3e3232cc5d5210a34dc17f83bb0b7a1a243318659209e1a8c82286130c2a51768118ffb014208dc0bf803128a70fb4a15c3ef0cf310441b246598c9e1a1451d89c716d60b94131945304621ebc2e880b70e221f0c39a82510cf219640f1855d1d9a2fe269bcbbd208a2ee2641c6850baa4cd4842848f11c216f4318925d177a108423c864f286e2a341708267023a0acc39387b91a6e34449058c829773289498f8bb8a23350ac88c88e1266a16f4a2e945f28c31a74a2dc60f211150ae88c88e1266a50aca30945f208a1384a2d5461a66a2384a1591190b7a4974a2fc4dd177950ae2de8bdb24ba50aaa2ecbdb21422b3aa15cbdb208a50aaa2dca0b263e2d9aa15ca2d263e2f529b2c35f060625728fac2e52855446699a92be9c271e4c19948e18baa4cd488c9085091e1a24a2d91f51c260bd43378d211f1a408c23c88e111c62b1c0b6908e9c271754842868923a6384a8fad45b2232175499a9085077616f434491f51c2605b418c94472822423c47193651085384e2478ac712fa2acc23c80b71ac6384c8be9022a8b744641dd8fe3091e0bfc99a863120fa11e47df9437064951663eb9172a86f198c844507d935a08c4a1b907d22e51ac633186b0a86718c456384792865515e6ff81a51cf550fe057825ca23350a499a85bd28ae51642ea86310d261f5c3ee878d0e8e516ca1f82e1245a4464198545ba3a646daa2cc4b516ba2b3c18c827126d226e405b8dfea8af18c49fc8b5d137202dc11885d122e61f6438a90a6a8ab0b94210864f271e1f0ca29c7330d0a098ca25d4150f714cd699a944aa8a3468c5b5544f85ca1ebc9c789aca8774fb454053f58c624fd434984b527fa2a029fac7d127da403c5405335a66a18c48b987d10fba400c3a3943b27ea4ecca26543ba66a50a631891730fba1d1ca1482e5232e50ec4dc5429a85228b2a26c97d13e609547fb543fa87e2a0299ad3352897178435c83bb1fc651265de940389ce2daa99ac5e127660eec7f1863122e6500c3ec87d70fa21c543c69003266a08bc87f8969288b09548d18a62a80718c48b987d90e2a1784a019445288f05b419191b8a88b25f49ed8ab2a80718c4a01543d82ba4b82a1bc9ad04aa468c5a853358c6250f452551f580f6010c01e8075266a47d22f0c6b90bc250dc5ed45e18c62178425a91730fb21c544dc822b28870954a2145e18bc226e412a822b0f361f6438a9443a3462d72a20c78d0eea18c4222867705d6043aa1ec5db08f22b1a2f0d4370baa50f496f863122e61f4480785e0a87b50dc31891730fba1d1ca1e943f89c2298aa1ec2e1232e50ee2708998a86f1ae4a1b543994b60b848cb898ca86f13845b5543587460da2a19cadf149650c634991590bb547565548ad90f0a0d548ea542f8a322fd23c2cadf22fe2b622bfc4230f0a1b1c714849f0afe2cb2a16d19f2306176aa15c25523013d5618e8f54a84f509c2ed542989c2282aa13c7c1255b194495654098d0a099c32892210bb5501618f8370a79f175c2a953c1874a0da29cfc2e524ce1eba980c1631c5146de2f08acea2ab010c0208540866f06b419b4d57a73e4f026a6c66108d133e63e587472215312e06d80ba8cdf0b9498045e189c22aca2edc651236d093e98491548493092425c84b3159d092655484ad154d024604886370d7a093c12485db082616f41dd83ed014e1dcc4ea45db84921af40488b3b0bb62ba431b85b3097e1a5c3e890030fb219fc4ea8231282a50245be45db8122092435e824f0c6e2cec2d984bf0d2e1f644a6894f0d1619fc0b68fdd213a0c645228b3b16fa0ec438589d504aa08ac79192c3047e33e460381c50bc2176c2f385eb0a9614f46ab8c4b26f60fdc6a64249849e024433793cf049150060368032a79f461c3e8900327e942a69fe93ed0d250926048866f0d7a18dc8b987d90e2a09244dbc99315fa268611890a88493024435e866f049e501481c863722e616cc25f82ff0cfe0caca0084a7075e0f040608e050492268427389b684931f4480194150fba1d1c3ec82310f1e09249e754098ba247faa02c15d01224644337539388264aee2de83bb07d947563eb8775088519be12786bd012218dc8ea8985102a204c0b68fdd22e640e418c87d7136e19bc3c6938e8ee716d48b982550456) (ReplayFast.packedGroup 6 0xb844e1c793232d25a64b489c3151a2d4612a92aa938708c431884bf21161f643e887152006414ca2249698c62271c4b484bf27da422a4aed00324f51e2e33086b68f0b17547eb470184960ac4318878b0f0a270c33f84bf0b66422c3ec87d70fa21f743c690030e8e51349b28b51289e1c044ae4b51884e50549b2815d09520ebc117927b0f1e25742e88a0a93872b7c4e391f514751e2e360832b1f291e1613783050c62198c3c58b1d0f0a123c4e18adf158e25f42db908b084211e411582550fb23eb48ea8f3d0e161ab432285e70bd63ff24e1c631138645cca01900e938708bc34287d90fae1f443ee878d20061d1ca0a87a30602057430589c3271e0cc412a89ac93871dd438585b705620b645eb89c30c2a19145a884a8938718c415182a5038a042411f844504aa320a3c2c663163a1e2c158868b084e470c4e1897d15b21e142db82550fae1f745eb91069387198c158868b084e470c18286311386271c5fa85b706aa2f6c3c0878d17ae3f7c8a9855d17f24f3c90c937b1ec92f6e12a822f0e2651425ebc2d906aa18c43c08775237e3f7c0e286710542042422549c38562109c18286310b66422c3ec87d70fa21f743ba90030e8e2ec419883330f4609540ae89c309524b3c0c9835506820aec73a4bb1a82a43b434282b1084e18c411787a30602057430584a924862d461d789c31e462d9a58ec5d50d6d2a065de907d158d1e2e1588305097e51244e386630d16109c7f191c316d60f045fa8341016e03041aa8df884970c143188aa9165a08bc8b987d90fa21f7438a90030e8e43fc4c6877304aa0d7c84a8301011e0cc40668269049517863258a0105ca1efc4c6457f8b9e415a158d47d049309242f0831d0f160ac45ee84b30bc209243608319147a0b947c792091392396412a8f5e85631784124831d0f161784158830521aa15fc17a866f1a2e346c54084230cde18c458e91732396271c3a19196963b19bca034a818c622f6c5168a8121161eee9ec87d68aff1e2c2f082b10f760c1486a8631163a0574714857f0f121c443ed917316d64f6c4e34b1da00a09223ddd42917b517863c585e1163a2d443dd8bdc9373174c4dc47bb947a0b9425983050f752d4658e85e104921ae495c82f50cde3db258ecff90bc12b3e35c86a08bc30c1486a8b51060a43542f08fb08f170c1458e84e115e50ac618c824985622b3c27182488563092418193dd05620c7c3c542b184921e2c27182b0946f40342dd8fbf0d3e3e743218355146d26e62b590c10a710ac6325863121ba2a0417082671372173c82d87e50e521e34158922d271e078c2ae8bb103ca4ee45eb50dd860628b43219241060628b4137864b0b6e26e411785cf0f7e095486e82d90e0a4fcc151524186060c14500831f236f0c141818a011ff3190c5aec5bb0d491e2e12486310c961e2c2718bdb0b66415c2e68b5c8f170c142718b1c849309243c58ae08f772cbc1b88f6b17ee4c241aa83691f311e2e5ee830524822cba124c7bb0d723fe43c58248a24f0bd47c74249860a09242ea831f13e60b943ad82f50b762aa48228fbf15b20d547bd475b8cc61d6a3c5cff90f761ae4182831f224e058c3c593651402263439b90450e164b0c5945127863e26e451682310f5e1cdc38a94429ff33d143dd4fbfa55e0da41d185ec9e8b1ae46b3478b82c638a43c593649acf16ec35147bb860a18c486a87bb17ba2b849f18c008f7746dc18290d50bc2359c7a291270c624fd45468bdb0ca2099c21187bb0e6a43fa7a2c6630bc242225a8c6c11f6123861928fc08cb3391c7ea843d1f890c16182947f1ff23efc470866f05ea2d44340864b1e8a19644f9826127ce1f9482d85cf12f919665a88f450c963efc470866f05ea196431882670b0e162c3e085db08660ca47b9511d8c2a128a7a2c8e11f7e278c1818a4a96a323847a24305a52a44741828fbf11c20bd433786590d82521c3188f6d1eea0c2c7fd842716a14a5688e83051f7e238417a866f0cb21b04a439295177d4f7651684df141544767df93dd28e24f7432c911d0c963efc47082f50cde19643608d1f1a4618c48b994750fae17349ec8a0aa8e351c454053dd9f7e238417a866f0cb21b0468f8d230c6228f45478c0117ba194413084b508461eec9ee5487889a11e42478f8c91c3521c470548984e2520e0b69396a2eb173482d458b8d02162a470cfbf0cb24f2c36088e1089a11e4247917491c34f2ca418fbf0c622384a44928d158d5226325928d14f22ef41338579252151c626f8a6291c31964a41947109c64f2c7df88e117b5520e32c948315c1517e210945ea90719647df8a8f0c624f2c8548c00a8bf517ca25c6850e66512aa40c5cf20b551563338ecc9f7f3efca44948309d2192c51289ad05ca1efa7dfd4891f7e520c32c8a3d05ca520432c9454a9134f2c7dfc65929060c14a448ea90c6213a45a8c64b177a51d42e68b509d531b042478bbf147a11e41728fbf1f1a3eb4904901705760c2c7778e8503263aa2a44c305290f520c6ef8659122e244c9e48bbf09ba2f72a42ca2506062b1aa2ac631177e2b84a2a8a3c860b0c1432c86c12906123c318832b1f7e11e45de8ac7135a50f62da87de9bbf13a46ef500fa2e62ef2182c65918022b8432c863122e608bc3e89003201e0c14a1e8bdc9333173c4cc5483a51a)) (q (ReplayFast.packedGroup 6 0x46ca56cd4250aad2b1e1ce841c956716ec32089b8951f4a3c0984a8d8e661b1c8e2830090b716e442d4a8984621eea540c1e50d9529e61179187214a0c02531c31d26fd296e1d88e5a947718c48a64a258842397a4e4c263045e073418392fd0515271e2e78231246d266621391f29223400c3cb469f8c860c7c34f4305860a1e2a43cced1033a37da42dc56b0bdd1eee2e883b10f551ee61da93f68a7316e429c479d8c4e0f1c1df84a886bb0d741a54785a69a4d5c251475b9fc2400c962471382d60f0425447018a364f82306c4bf211514ee1948f74878f09e49e8434fa7fa1a4a1a0d085060b16747f142b18cc218a2149c3252875092e2dd86b90d39057e125815f063e0c741e3863105620bd433782930d020c140be83291c4a3dcc6848341087610dca314305865219bc17a8713091e4af4a4242b18496057c18f82b1063a0a4c306816b02ce0d3c32582b10d160c1431884270cd20d0442e885b155227cc559906105ca173482d87e70fca43b438f878d0f0a19d432085bf0aba18a429d825f038a0a1a1a0c30506811836149824b02be0c7c18e8713069f13a4a424341860608bc50085b70f3a282a149c24b02be0c7c18e83c70c19057e1e386c102be0a4c17a866f1a3e348c1a08a8d1476300432893d90fca45d45b54341878e057c14982f50d8219bc6918d1f0562092c190816d1d3e0d04325866f0c62488c199819322e651d43eb85cd0e52282c8eb8a62868319bc3188a8f22e61eec51e429384960c641e383050eb60f1c0af824b06320ca436083050c620a4c32587011f810a4e2da8ae1151e08bc94e415f878e092c182829302be0c841a087b90b6618c4754864b069e415a380c4bf0e0105862e6947482bf0a4c1e3815f177a13a4600415f878e0a4c318816122e61f5c3e88fe12006057c325905b069f173c27489ac82bf1dd41e3824b06320a04182863102bd058618284bf1bbe2cba0afcae1122a2cbc4888bbf045e1e8c180815f084211e4327816104d20d3ca204293878e0c14318829306821ee425f908b0b661f6438a88790c96266482b487996da4f6c4e447b9947630044e385e185ca192c3df43418bc22cba149c6690562109c1e3824b0d160c14318831904de470c25185a10c520a4c1a0815d02f221e43dc8a2490f321e4512cc0109d62daa43cc30510f216dc360863122e61f447f0900314b62b8451287a3032e3b3a52dc64b1332416a512c7d120061f5c3ba87d917622b8243ccb2f0fc313ac57947b9a2e612fc3e8918f15511d6e5968adf18022dac34dc22f0b6e1e721a0c2b1084e1a2c33491c304de092c18c83c70d820c14253909d068218a414e832b1c7e3f042208fb8878f0ac41e3816d04960c7418c869b0e26123c33782f5060a18c45eb875b0f72108423c8f8b1a2a344425f942714751ee63288631177a403c512867f0fc11d6e2478a7914b64de2389d03905611a6e1e382b102da09dc191866321f20c5c0b68713211d0f1e12582b10c621a6c1e382f50cde21e4247875b158e108423c8d151a22518a3adc69b078e0ac41258879091e092c19087b90eb6263635c904490f30c847f1859d22921e2a1e3c69b04960c7c43c83c715b121e634d866110870c9458e43c7860a18c41e3898c869f1b94221834f0d850f1e3188421108611e41588305269a2a040ae84a5094e1854217859507822ca443c8a5b27fa50bc1e34a5b9512296a594d1551aad210e487857b10852b661828aa915be12fca194a89897e2a324c6c22f16222ef453c85b7253921e6182863110f2263428c83552812110c54687750fae422a540c3050c6250b43d18a5b151a42b425f87dd211526365fa921f151121e6596921f14b51e162db8ad91fde27ca3adcbb9158d1a6e125869b0eb60c82389c07500ee06cca09469b84960c7c34d866310f226343278479056209bc18286310e261dd43c687cf271e157416c8a810f0a107c30a85b9279a455429c81d522f201cc9ac4a8189ce2bca4c6c631150121e6125831f05621a2c18286312386128c1d7898d15021c4c23c87750f0b1e141aa854328051e162738b668e271c4c3eb917315be271c4d08b6a8d37198c12582b10d16109c3c28321094616742d0878b210a1a6c3148279058a11b42398055073e4d6403b84988f0b092c158831f0f0a109c3458663238609bc1828631207205ac251934d075e169c2d0898d0c520a6c43c8b291a2e232c1a34879921a12fc43c4d178b4e4d3c0e182c908e60e7c1a24b29884e198c9dd846d00aa049c16481c3006526365548b2d131a2bcc5948685045e45cc2da8d1690f321e4486885b0ffe227448085b70cfe422c1178d178ba214648344c83845609548d4424b84964dfc1584bdb884e12a25ebcb2d22e61e4ca1c4a4b82da0c5451bc5a709510d663259480849728dc1258359060a2aa42db864b06e22b64559851907621eb44be4a3786b208bc12591b70b6e1e741818a0b1ff2092a4b4c041007e0aa23cec5cd076248ea380d4750b9a2bca1acc24b12d21e741828a371552292c17086b90e020d647b64a378baa18c41828a370d72478438090850502123c3dc8bb8946f296c7ac92ab0aba094c2dd86b90bdd25a6125875b0f3b2b843ce8ff914791e761828b2f0f3a0dc45fb47018baa1ae451b424b8e02092c4b4863115be25f452584bf2116) (ReplayFast.packedGroup 6 0x12cc2244be186aa3d2c8e24b338c862cca5a2c477179d2cce2758b7a95c718548c24adb8c2a45ea4e5c68326c1270e26a8af8924712fc83e8fde900b201432289cb0c8a201488087d12006270c5f091cf12462b8a4e1c645100a08ac56d91010fa2400c5a28c0713862a4c30a944715c60d7ca0a815d0cfe3fec59985b30f762dba8b7c62b22e52d16322880509d62dba4e1c8050c8a270c491c91f12462dbc27093c917c1270e322880515c644043e89003221e272a4d3c9c322e520164028645134e2b6c3158b4522e608ac12a91b10fb142961af90a521bd44668ea874122154406315917315b541b60af9049812245da573ce2920921832402cadb15ce192c402862b16e3173ca3a4ae795ce191456d906d100a190c448861516e20cac7e04b71897e12d459a8be51ff60cac5b88b72a0db2b9c322892f12564f245f2900d89c22dca225c0370076112a5b8d14f20d92b9e353945b0122057c57388049497185c30a831914952b9e56d899b897625ae0d69080900b1914573815f16e227340488645100a25ac56d862b223225fc2cd93f91375166e30a860f0b361aba402c64513362014401824912fe4f2427089ba9ecb488c1994b718c8a13ac4cd4ae78c8a13544cd4adb8c8a190c6028ba315b6057c26a8b70853f1e8c12a829e95b719143218ba30c1e2b6c604809121112b6e322864309d62dc2564c39f06fd2ad655a84eb09aa2b6c57384e715912b9e1a78ae69cbf0eac9b64d2385ca18cc33a4d1f8b761a720dec1bd05a9341e0de81f2959b0e94021804f01ba407a21bd1530abe45ba219c6330e3e1e34918938d1cbd0a261448a2282270504078811285132d4421b828908660c744fc47259fbe0d547a5471d8a8a3e0a36bc091209d10ce1448437055a0bd45a8871d0aba098431882e10ca20c7456692310e361c943e585db1f16057c0488d231a3e10cc36b4acd838a073482c8ae48e3b18c41708b51245a1f2c3a3831d22022b9482280912216057a144c8910c620ab417a82e116a20a2433f8d1f1a0e1c744fc8acd27b21f5c7f48693155a12d49468ad68e3b0b8468f867f0c621c749ec94588e3b0b8451584710e39341e31882e1271e1f0c681c6c722e50a2644882ad05ea2d445758a471a06098431882e11a46347c95694270e360a2421d8f8e9a07108c2108bf108e22f4a21bc43711220ab417a82e11ed9224604886c08e3b28d425a8f8e8bef132c0af44378bee0ab417a843702be0b845a883710e3920d6170910a8e3b11f41e2871d06aa3d949e08f688e3b2b94495892f28ba132c5f245f7855a0bd417080911ed910de31882ad05ea2d443288835086e057c0489211201a2ab44468891166a3f7428c8b270d06108c2fb44379f160b847b587c30e3a1f0413086311a0e0a2421b8d02906b2d444fc8a03106620d4a2e9211146a057c2638a12a423024482e4d039a064ab28ffc4f51ecd015e1c58056a3eb4d74873917e9d4307142ae905890b716e442d856b1d41441e2de9106a3e703bc36a4b518b0e09245a889aaa3db1ee45a650ffa7fe43fa8f1d05925d215528ebc62d0bb61f0c8eac7330d8e414c2c08690a39b1a0ca3351bf8c7646fa811c68b2045472e2d0921095bf1a2c56f51c58c76478a306c6370c193f7e31d8fdea38709e49a751b78b6247322c8c6bb0b2146ce16c9278a35315742af8553181d467e2de85ee976316c42af91cd0f231e448a945918b221a745d8860f0b3a1aba2c8c5910b2a1abc8c7c61b0945462e3328ab2a2eb0ea420e51558cbe4f3a8a6c41307da0fa493783b9240a4b628a4c413276e17d2883c4130be5396e2098d110a1a06bc72d439ba27e0e6a350c31f0d4143a635d9044a1830d147f145378a6e45fa73ac5bf22a910161aa84049c8315ac29e4cf9887239025dac6cd060114ee03e841c8a6f157c29d4405880a14da29dd1591fe10d3e35e92be849333e412482670ca20b84860853b0b0e024495f90e90c624fb41a78e7517690d3e318834ea1d314ec854c6b90b76518229dccf90a76161c04886311ce914ee29d82490c62161c8548bf08a77161c04882e105fe0ab42dd869d0c860bd429d4e758ca2099c73a87332896467c20f8df89e9f08c41804a8d8d262a343e887270e82400c7a74cf999f2057a86ec46b073a51aa73ac2e11ce909262c384cb09360924048842305c218c43288267289639d63a087c30666176c0d38e7499f30b8467c8f8aa18318c4a2f50858732016a83ed0e70d2d403e2dd86a38d7e1a8a7fecb8d08f62e027f7c47b17113efe7c78f8909fe3b3a7c5c47d0c62176a7acc4030be13cf62d991fe9d531a142e782310f1d1a8632186a096d72dac39a4e7588ea144272fc63324ed396e24a85bd08260eb41d293a925b12b662e98ad89c7f0b841594113a316044a2c3c58704ce194417084350e520acc39f93c49bf305742524d5788fa057a219c4331f1d346e25284a70c2a43a268ac5cf1a29345e2888f390a2534562e6899e852b0a540c8456f81ee4e2a2abc5d30aad0de62b786650ba60de42a94d118826144a684c0ad077a0fb2600c66508d928963188a2497eb16e4594c64516512f5e2bc9056977304241504adf8a422b7a5d8d11d0d39216e2e9885a96d71c7c1434a818a362a022a6c60f0a992b662dc856b15b12d9e8f687d695e712642374adf884e))) (q (q (ReplayFast.packedGroup 6 0x2d34079c4b70b5a19fc2b385650a32108c1aa860d0fb21f5c87687650eea471437f91df23a203cc45883f90472296a2c6c5670abe15941408b37128224f45d480f386aa108c25985ad0c1a2b9c3ec87d721da1d943ba858d0dfe477c224844301e603440a0913c87ef2014255855f112622bc5bc86cb100a12ac2af88931f8a22bc59b83f7175122be83688af0d963f14491889307ee2d92457ca4b0c1e174c2ae93f11d9a1b2c7e28923112612ac1fb88af157609249f48a68a0db3f1449188050d9616b444984ab0a3218545cb867f131e2b145a690df0fa22a244d543b1969a0ec47914fc5900a1b2c2d684ab0abe1574449864315b641b47e28b9717d6174c920815f09761a643ed86c90d8249da7e2c5bd100a12ac2af855d112619143078fc51752174c76685532062494c20985f107d2038ca3452798b4e0f9a929c8050956224c2ae8fc50abe2ea42e9927925b22e842638b4c9f8b2014255855f1126494c2e98fc4a4a712ac2ae906d0d9612d4402916d0fb61b249299276a4f3190c36052778b7a4b642f6815f1aae100c28152539126190c448524181224b62908c7bb22b23e2a836d06d0956224c90881ad174148460d6815ea3533d4c2948efea0db41b42ae86450c1e16f42e98ecd0826154c2f88215206251da791cf23135541b656d88050956157c449904997d63f162708b789d532fc42638b7e8d97224c3218b7f0d9612ac4498643175e13540af4d1589c22fc2365c60f0c8620142558893175e157c6078d150ba6191481880910aba4b6459e86150a323b342d786cb215537e606e94688d972dfc0f184b317e2263c5758685045e1b2c4eb4d158abe303c2e991a887ef191440285ad097e45fc3ec876528160f141aa88930c8622447e2903106ce0da47e6802b01020fdc05e8e14936f132c26a8b649247224c52c84ab12462ab44028643167a16b486f87d90e2a26da52cc893095629648368a591606175c3078b258d7a1aba52cc4ab14b220142d689230c2a132c26a8af1130f135455089871bf2429252cc8930956190c585904902be135457d49239126190c3078923167a2c2c2eb8a590c8612ac4918a4b1616057c2658b249247224c32186150c1e248c4cf85d71496435468a8a5906460c643228617131229541a786bd15fe484408e936915da02dc6da4d158d7a42ca4cfcb0d131e401a491c8931246292c59388932841248e4cf89230bae224c255860f0bee296604886ae933f2014255892324a60c8c5258a5905c245fc3eb878d1f164e3c0af834f161d248e255862b24a60c8c4c489cf14a9224e2558923100a16b444984d709d6192c315899f075e34541aa84bf0c1a1f643eb87d121da1d943c68fe11fbe47141ee83d9290215942b380390fee0344875847f05d619da68ad241133e0ebc2558923100a16b430a917b09d6192c28c898729021f9c7548a4b1541267e88e9240924749dc40289230b5e490430a84ab09d6192c28c8643157234544cf905b0fce3aa41d784a29247490430a917b09d6248a93bca4b2483138c321924109d62d8a920d2410b9e49b62758996a48312ac315864b28e945b625a917e8a870d54306916d0a8548ee873860c9127224c7acc4e315c713ac5a0489395c613ac44a889327922aba571cae3100a18546fc935e966713a45c04ae38c8613ac5a54ac38486033c11f4aab8ace08249ae4a379572161c53349cf85c2269a4d4d39122fd266e2e685cf12e9263e0b68a37282125be30a860f08d1248e3218afa8f7716b434c44ab8956138c3dd880d09551eee25587bb149613ac55b44ab8f7612ac4a6894f15d2248c9e48bee924712ac2708b7c8f7712ac4028b330b5a18ac3dd8923175a4fac5f7492389c620362758b608fbf17342718b608f772ccc25588050b5a18ac30a860f0f7627544d4929120ea4d7c4b789cf02ba3fec4c789230aba3b340f8880b101a4d623ddcb33100a446c3e89003095616b433f85190c56185411887df06be05747fd8b3b0f762df2255c8051666488c4cd911b0fa2271480184ab2446266c4028b3324762f642d6867f0a321854118835f02ba3fec59587bb16d1266e4cd84d51691266e91d899b138713545b0499b89562ccc402911b0fa2400c315899b27de446c3ee8747035a0cd412984bb0fb21d942ea929317b6270c4cec3af0b2a16b41aa892307b215747ac499b89562ccc402911b097613443ec87650fa216b430a899b02ba3fec58b840516ad266e801835f136512ae255899b24462ccc5a484bb1339266e9118b68895748ec9118805166616b433f85190c562b0c2558bd915ba2b8c59584bf07621a5c3ec8f23138912ae561923b100a2ccc2d684bb22fe1f643b2840509562b4c56d8aaa8957201459985ad097645fc3ec8765080a266c4c785bd2476175426889bd0c2a184c4d984ab0f152b0e91d9223166618545c98b9d158649044b589a8a48312f48c28b08a477488c4028b330b5a19fc28c923724760ed4920917f1e461f62920d23b2446131c4e247b984621ee291dd223166648dc4cecb6912d6267291bc4b1096a2e72918c4cb09ba2eea911c60f2201487e25a84b716114846249920b025e496c04193410541440635e90889667190c5998c1124221af48808bfca423190c599945b182146c62098514a20313545bd4f4b810249b2224c42306aa) (ReplayFast.packedGroup 6 0x292411883fd14f619fc18086051fe2157476681e314be17443c783ff04a11726192858e847308e432184ab0b0a112c53f840501e61af40af858d9f160b843e5874704aa0cda11cc6430956112c53f840501e62014322860f05c208e42ae855f179645547669031227e09548d48215207a00b409893b704ba37e49d380e71bea39c40cc8ece8473190c07984ab0b0a112c53f84050c5620142ea8645245a1f243e590ed0e8e3f7c58c825505c20cdc11c815e880b03cc30790890b0a224c048858d0896172407988050b0a12ac0af87bb0fb21d9425d83fd0b5a1854308896d12ca10148bd8a588c2320142c284ab0bef48440af45c98b0a12ac0af84d50996265a2c6c44b0b0a03cc255864312e226d4124834f1306057c52584cb137d112e2558585089616340af458f8d7a1aca225c44b01e6183c58e444b81e60c8c265858f09aa06b42e48585097606b4079860f21121ab4225908112e9112e2c284bb095620143dd87d921da1f5c3ba87dd0e8e06b423e87db0d9218ac2d686110a06112c19a833304a6035c55582eb0bee1fdc20492430c1629e2308c3530aca14aa2fbc4ab0b0a20143dd84bb0fb21d942d6862b0c2a42940ae84a9077626744c345c98b0a12ec84089968b1f1354079860f2112132c2c786430c2a2d8c8bd8afa8b1f13b432180f30d5a06b42558585100a191431586150c1e0d5414e855d0abe2ddc5ac91550aaa40c4164846d26a2466c05f8dcc8b0b17242c688050b1e16b42c284ab0bee2b040b190a5134917de26585c98bee26542e481ad0b1e18ac1fb45f789aa17262c68b8d0b1a2d0c4d2858d0b0a2b04402858f095618542e882310b5a19fc28c90a5223605743ec8f3d1ff62c0a2c7c58d0c862d2c32184d5173d161652585850b1b488c0794239a5b2441c11182388b0b190c31583b1172a151e4d18537971a11fe0d683f7a2e61e4c84a43f3895618ac4e743b1899613845a140f3912603cc1fb8ac507e611fc1d88b9688ff2014449864301e62ebc851911a876303cc44988050c862ebc1fb8ac522361f4480183b1161a18549f78ffa87ef18ac44980f30c862ebc1f983b1161a201430a9185172e26ac2d6867f0a3245cc8f687d887e708ac4d543b1900a224c32180f3175e16b433f851907e60ec43ec43f39126190c079916f175d0d6e1d0837c84531a1454440f381e620141ad83f7100a0d6c2d6822901e6224c255862b12462cdc32683f30f2e1f043e889a887fb193425d853687e71dbc25588930452248c59b864d07e620141ad85ad01e618ac30a83fd163611fc8bf87d70f1a19cc23a896f06d6151c2e48afc88ff19fc4cf8fe3155a2bf41d7822f0e010ff63de8afc87e70d6c11480f311262014803917f0fb243b47ef942286b708a40798893100a190c30b8b3d1fbe1e5c3c1835b07e62fc4714930102ba454457543f38c2a263c1148643112612ac0798805167a3f7c87687c90f9e2f4c1f9864520624f044b743f3895618ac40280f31126190c1148b3d053a057c048835506563ee21adc643112612ac40280f304522cf47ef90ed0f921f3c5e985a706b63f8c5f8435b8c86224c72e429d9fbe43b43e4847d09723fc430190c8853706e411b422995b60a6c2d3859f0b7a03cc44984ab100a190c315822917e223fc2d6829d0a561e0487687d70f921a643e7815f11222edc209924107da441c057835b091a06bc8d8429d91260a6c255834d053a26dc0af429d8b4e16f420983e684530a6c2d385bd01e612ac402862b0bee104c11493a3053908a6449864304522dfa14ec5ad243a45b2114c8050b6216f4209859f0c86224c04885f304a6448411488050a32275c2e8858e853716f407988930956201431586170c2a184c308860f05362b6c23f829d16ca45b43ec87d70fa21e943c687830f9e2d6c1f99385075e16142d485d32092193496843f382ba058c18a8aba853b201423f85ad0c56190c255889301e60a6c56d829d0a32191430b858d062a138420991210b7a2b5c448914d247e461c1178dff0fb23ea41f983fd0f1d1636402847f0b1a22be3e186cb8d8e446a2c6c62b0c862014255889301e60a6c56d829d08fe16343c094588b1b16b4209935d0a5607141a683e902f605dc15082d90cfa11d444891b088ff190c4498adb1ef10a760af8ea91aae057c2d6869909761f643eb90ed0eea1e349ae8ff10cfa071430182d91772111214dc61522f6190c4498f790c562014255889301e616f42d6911b0fb243b4295834d0b1a104c365829d09da445414d83e6853b446c3eb878d0fb243b42d684b527220c643028a7915ad0a6e40285ad01e618ac88d87d921da14ac1a683e9247e1f5c3c6829d078a12ac23f8651053511fe2d6852b06a64d7401c86730cea11fc21e8aab1c86367c02380cb21850a6e2ce84ab01e6201488d87d70f1a1f3c3e88783053a0a6c44986170c1e180c326904927e222bc1d78a6916b62d948e1849f20c6057494048af8c1e16749f8861709c20fc454391c320c605fc94046cb87760f9a2c6c80501e6446c3eb878d0c26224c255815f1fe219342c690230ba613545bc458d8956057c44989b687ef48ec7ef42398b7a50fc8a640f3912618ac140880509561b2c1fb8fc50b1a248c07984b7076616b433f851922fe1f6479188051f8a18ac25588930d960fdc2c689230502)) (q (ReplayFast.packedGroup 6 0x17bc5dc855d0b2616645ed8bfd8bde147c5eb4bdb97b22f6c2ae85930b3217b451c8cd10a52351c5f9c3a3210d2f6e2ae85930b322f642f682210a3e14842928c0317b6354c2a281f519cd2f6e28f892f125603ac11086190c4a187c2908613073a42fc80f92f522752f6628f8bbb17af22445d24bbb8a422ee64488bb6929f250c2af894e976f2ea42af8bac976b442488d4b9d8a9e0c525bbc51f0a423024607855f18212da62908525104248f25b3cdf921992d7697c8ca29657333c594c23b18592b9e5348be48c0f16842c9860694d314942918a6895bb41f42954adb98be10f46784aab8b26184c0c286a495173344690828318e12a2610c906a950b1a9418e832a94f702445d7435b8a42148c1ad4a69868e427252fc1ad17ed296e70b8cb894b32e2c5a684d9172d293e3128613054e147c2908d6b19a23484638828312dd292e9978caa94931864311850908d128e628f852524b1273e18c82a2938b08bc131832f176a448a4d4cccd0a52350a4d0c5a10a3e164c29183a3133f0fb41b3499d81fa4cb24cacd0b19de0cbc656498f85063c324c3c923001125c61d5864292df291451f855f148125b62cb859f0bdd248e0af8ba09217039c72c48ff8752434c24c48bd82be0022458c5b521bd224e77884f91fa514067788fd50a023f4a434c03103e20df242cc15f1179210e27f84fd1fa120fe6ab8676907b2d9c34b42f385220bca1e3c3c71ffd201630786150f1d1fde35f869c8fab385474381991de11f3e70884011f911f163e2885d0faa21a435e87ce8fab13ac42947cf90a64afc27388588f931984213878e8f8b13b4465449180e601bc24847bd8c9a1f523ddc1cd05ca3c122ebc5d70cbe4fc23d2c06f00e612523c9c22b214d1e3e028805508e50f5e1eb83cd0f1d1cc607a91aa80cb015403247078996135c5f747019f3238d421e8faa8d9b1ebc36692c28a97172c2a54585845e173c2c242f78b8e08bc2db82f68d5b0bd47ba4699896e422a322d1c30a66155221ac71f0869182e1ce837e873717fc348400980120e6c5fe460981e61a2c2d083c128311336345941b09510dee079868b084e19848338bda801313340048add07362ff48228bf30b621824595837b24f6073439b90ed237e2e721bdc39b17fa28e418f837a8c130e6c5fe860b17b241145f985b100122b742e1905d27960eec82786091472185493d81cd1ff61cdc0bf90ed253d0e6e5b489c50736057434c87370e2a191234cc00906be2b72322c00913422b721cdcb9d073628e40048add0bf7098c53c439b8d320e6c2fd860b17b20eec21685b500122b741178b69138a02dc2e88255214e1c442de87070482029ca2945fb973a2cac25f91c90fa216d40048add0bf619145b4439b8d32182c5ec890b094e10b4217859507351a6630584a517b1182634f8a390c7e2e72303c0ad07dd180628c85ad20d2446a2fdc6070bf6180430487c48c8b08a44e246438a42147c2bb44cd899a1ae45ff461181e60c7c5ae45f7845e161639885850bfe3fca2c2d05b0bf21cc22a5d10f03ca43d4126427f843e076a004c6990c22190c356827f0a960b6454582db147203cc151913f038a464c4e2825504564a2c004821b03b647845fe85b5047e1c143878644801300248d591308a971ab4308827f062a08d44e282550b0a1a642a58a9b1cb202f400485f71d79152e34686110d32161435689c504aa09fc18a85970b3e168c3808a3901e60c447968ec1252e152c9d58da88e030a0417a8e971e5a3b042a581951bd509fe30886ad138a09542c28699151609fc1388a3905ea0b6c74b8f2d1d824edc0c981291ccd1ab64e2831914720c745fe86390d322a2c16d89a68c87190c356831914711ab634c8a8b0c220a0416d82f50e021b04356876f832e3a7a380c31d0c87161434c8a8b0c224e5c1388a3905ea0b6c74b81971d81161634c8a8b0c22242c48481a70b0a2ffc8de8a390c861ab63568bfc8b0b1a64545858517fa0c743808a3905ea0b6c35c8f6c8e032424485945d17b20c7430880f304e247ac8dc86ab236a48c22c2c1a7138a16141fb46ada0021e4c7fa46998c22242c4848699063a51748f28bd909c62ffa34cc61104ee242c4848bfd0d3228e40798319282216248f28bbb09d22ffa34cc9c504aa08ac7fa87d90e2a19168d18b688c8751742718bd88c23182c0b68bd88c1713845b44603842e484a2fec0f305520a9410e91948bef36a409493b7033a379a2c6ce7b033237fa2c2c6371739156611d8c1a899b13ac5b444ab812a00ca225c68b27c9101630586030bfa15e45eb90c70d210ffe0798041007e0a9a1fed0db09990e6e1e083bb165108e62b5855907361552079c4ab0b0a08e4079860f220213440af42519c6611047cb42398b0a12ac402823902be094490884ab0b0a08e40af83ff09960ff21ffc0f30896183c525884287fb12ac2c2823902be112c1f9c4d514c1094612882ff089603cc307884284a3112c1288643149e0fcc5258a8487e7190c2c2844b095608e40af8251098e299a128c4ab0b0a08e40af858d080908e6079834f047209441f9840484a308e42c2844b04a20ff430780f3080a12ac84486bd12d6057a1fec83d107e12d49e48a7684a3201411c85850956183c28c80f3089610142d685c902be1eec3e890030fae1e343ec87150bee) (q (ReplayFast.packedGroup 6 0x148428f807f0aee16642c981150102148428f807f0aee019c2cc859301ce03ac65c85ed0d7e133400441ff8102148428f807f0aee019c2cc859303fe039c0758cb90bda1afc49184cd8102148428f807f0aee4d4498841ff8102148428f807f0aee16642c981158be233f428f852500fe03940ed8b2a80cf1334387811500ce35aa08ac4cd03fe045428f85210a4a089497f857712e20eb448592590bce1894309901913a1242e11289710b32164c2f9870f94f61b02266c1ff022a019c38782d9099a08944b89217139e16642c987910be5133630c85990c4618942c985210a46184c485808700e208843f585f10bde1b04448850506fa13342348a589217485c697470f8e1e019c08a82d90f2235aa387c115044a07fc16c851f0a421c3c2bb8971075a1e440c289d08f23147c290889112511c3e08a8067044a0b642cc86250a3e164c29085250c264bfc4b882a9038a49642f98891174a2ea43c88bac83ff045428f852503fe1c3c17781db022a07fc38782ef00ce242c90b8d2f1986308c11d89cf19d5242e08a80670b42188c28f85930a42148c309890b14921b04448850507da128c5cb836714f62c3425b92391ac929262908613149248e46b54a498a3e14841d280991ad5242e48589a19342421a485c11505b2147c290890b0d82224453d8929974a2ea45d689292235242e0ff870f022a0bbc033890b12e235aa485c5a10b260fac6ae8c2f1a8e24b448549d1a1e614544c3492da49a31c2387c11500ce4bfc1908d2e83ff045403381ff0102147c290920901320c6469741ff8e1e045416c80670a3e148472c81ff04aa24b44e641ff8b32147c2c985210a4a33f460f8225151209fc2bb83a1074e0eb401a80cd19a632fc1c283ab19e633c467b804b03fe17cc67a833b028a1b3c44883d1229524b62d889d713a224b44ea47918f224d72496d0df125345648a9490b87a22c323c9cc1b194e08ec651470f8b4618944948315195605940b4892d022a1894309890b202e1e4c381870f203524b6292852300ea5002494c1150b46189418c892d02f20c5c15d879300ea01b4494492d822a0c6403392ff197124a630c86230c4a187c30981832272036c3c9d0171cb24b74381470f8a3e1484020854f00e602622accc8f19220cbc6454115925a0454387932b00ce189428f861316ce0a9c2ac80a70f25154632685508f271e4c4948c0921fa275a494cff50c721f643b990ed236e27323c9ca3f148e258431a87728ab31c3c312861300ce4cac496811516ce0a9c525851f0a420c844948559194e32fc62f8283132a28fc5208a470616446c52489610fb206542e587150f252d9e525803f030e29a46f288c50b42164c494855919fa307c2f283ed19ea0f4c59e9007161915661978559194529266468c8f0476306208ac067022a29222b0c3ad0c850456387932b0c321894309856106420ffc153817d022a061c5b391329283085483545619aee2da4496870f2656019c28f8521063225045bb825d23ee0204071913301ea15dc2b04b778446410c2b0cccf0a3e408451f8a470ac2029c0c44941a6561864312830b0a9e0b4403a9468925b1484292892d10422502527c183054d292669789cf8bce34c24a0c92d01ce1c3c99580670c321894168825d034e168c312851f00f2088c195854f062a50440c19021147e291c4b0863507ed24b62cc85a10c46164c4e78a490be624b4527850709462502527d32b0c32168c31282d105aa052c0d98075173a0caa524c9cf0c3218943608703149e0b4416a8b7706b629225bbc5a30c4a4b5c07e83150655293e3608a890e05273e4e786c1034e1c3c312861303060a9c9018a7b11220fdc4d549cfa65618642cc86250b2617cc2f783ab01d224b416a814b0366190c283807914d2250629883f0925b166428f85930a4217cc2f783ab043215da494cce9198208ec610470f80ce166428f85930a4a28e413f85ef0d82385c65c87038b32164c2f7850b0be11bf6283929a8cbb32fc2948cf08ac318d40e6877312c1079e290852308c20dfa0e3ccbd0a52336a0a4c4bb097a2c32033c55d0292019c2c9859917f905265dc80670a3e301c2ae814917ae4bba0a4c51f00ce301c2908c030ac615845bb847504a6148428f8c030c9a18b44968929139a16d48b987730456172c3ec87d707ee1c2c38a878d019a08fc87886771fce06d417586fc80cf2ddc15685210b5a18d45ed82530cba24f44a08c0d0aca159c86f87d90fba1c2c3a38067042a27443b9822b047e2ed419a8529038e19c417580cd0da21c0c0f38cdb24aa3382033c5210cba30342ae8bb9195a2f6c9958b69147216642c98bbb0bda293c97680eb0292019a32ecbdb1472273c66189cf16ee2ee46f38521195a4cac2d086250a3e164c29186130e1e0c841538187176e19746668a69200d1c3e5ed855f0a42094c28f831912de2754961822b0e0a1c3c8d18b7c939f2ee43128613038a38444e785210a3e37e2708c529038a2ddc5dc8de70a4232b499585a10c4a147c2c985230c26384419082a7030e29a45db865d200e0d9c6a14e11838a1484312851f0c260a8c6fcc1cd12dd379e2af800917722f6c5b486c11bce06b40a58cba9bcf42c48884cad927e157c4a6466b8cd62cea5ffc23b18492f6e2ae85930b322eec2f74bb98aba16642c9852117b6) (ReplayFast.packedGroup 6 0x248e0288053130d1b2e8468ca48a2f0a8c15290150e62261a126c067049a0c9c69285210a4a019c0fd824d064e33640f281131a160b6c5208517063e303a28bc52100ce14940fd824d064e336428f81e518064a844b7424d932a145c51c824d03ca148428f8c030c4a168c18a8113063229042a7c2db039a3302126c6250b46145c18a899504a61484292806703f6044c28f8cd505b60c7418c8a41147e291c11585cb049a1b2c38845178a42149403381fb0a2e019c290892303ca24fc2a749958226019c52c8a5b065a265467792e3048e310252dc0670b461894196831694b31484292806703f6145a4c3cc7b055e335a4b7cab503ca26124a7cc5d18dd24be4978d48925b24b465841138226019c93990869287250c1cc83971aa9250e90a8d60925f356c2a28cde925b32942a28cb88f230f141b34517865a3362089c92f02260bce1478da0822724bc0338a590a2e019c496811302b6261c4a741138a3e044c5d282f30f2231ac2208d5e8f2310f421c8c6c85e731946a0843b1a8505261c983991a81044e497806712860bcc496811300ce27440e3892f12860bcc0a489cf0a8a25bc3c842f382a60bca3c8c521181e0b643c849438226019c4e881c7125e145c2cc85930a4208842f78943139e151454c8ba90122296c3608c0d06362d4455a4a5b80ce0bd252cc29105e9250e2cc85930a2e08842f7808700ce24bc2908523128605241bf829120864bca4e8c5210a4a4baa0a4c92d05b225bc0a4879114f50526089896f00aa27440a449138a42148c1be414994b229a44d489130292254252cd0d5135127462d085930a42148c23383e692df019c2c9925d05e9250e4c3930c925b25bc4a1892c939f34f42948cc692df25bc089492f8226145c03385990b2624bc4e889ce9493332c21e8c5a93a3274436085930c261a924e8c11313a21afc5ec49d1925e044c28b80670b32164c4e7c5ef274e054c496896f8a3e14845db8ba4925f145c03385990b26056c4b7892f130f056c2cc85930a0a4e9c2f8496f82b6019c4a7c2fb010e12624a1c15b0a2e019c2cc8593125f4e9c2f741138a2e019c2cc85931ad6044c0ad82fb274e021c2f8825b8a0a1262089c92f0a2e34bc28b821719ca012c1108cfd043a333c0fe8d451ac20e4401d851f128631bc21e8ba5039a096c11d8113185a05fc6504943844233f410e8ccf030e2ca2497c51700ce24bc0a982f31a5d24be28b892f1ac235ac6a282d918de10f43c88bae925f145c6b08d6b00ce1afc8ca8cb91aca13f44c34929958a29d45a88bac924721444a181e5102924466b58d470a52334246dcadb19ed1d162d186251739145e2908067044a147c8fd8576853b46dc08ac91124f5019e03385930c261a74033829d0e8a04544918517075a40ac04186428a2f045414e89230bca019c28f852504fe148c9029317053a1d144c381150b42164c30986a524ba0f9c943831d24064bfc494817903062aac84e892f199a33ec6ac8d431a32327c6af8c6d040e035c1c785170506236c089492f925e309c69f8d5507aa10e4586492fa40613ec6148d4107a6145c58649299bca13c4659492399fa16642c985f100ce1d1412a89231ac227546ab89aa92470ea424c815b02b2296a14ec11500ce28e449186bf0bce17ac667851f12520a7460381cd14890a764c3851f053a2e9451f847d05ca35841278d1c853b073414e49298b26497214ec62f0b42164c511829d08fa280c6b0925507cd248e1eb806692170eb429745178a42145c1aa8b3b166e280c326925e8a2f145c28f85211806301c5f28ae5147e1934341842304c648847f847458d7e16642c986130e1e4c142f9470f8b32164c2f785f3118a19ae11289708a5f088c32143d78b26184c34e411587ae045412e859300ce0f5c30c86250c26088410a8a8505a10f5e2ae80670b32164c29085ef0d7e0f5c3a2870f1216148460680670b62253c65685a10a3e164c29286130d4a4974534831d12de077c5f78ae90c7a07341178ccd095e19ac1f78b7d069a47343cb852e92170f5c2af852100ce164c28f86130d4a0c7418f8ab5263e25ba3a2c0090abe2fea387c59300ce184c2cc855d0bde0f5c35285210d7e147c2928185063e25bc0ef81cd197e3334651832f09fa33041278cca87af1c3c1eb851f00ce15742c985990bde1afc5fb86130d4a06143a28a5f196d1d1628f892f125629a45f284ad17491c3e28f80670aba164c2cc85ef0d7e045429281db03be020c10e81b3063e292a1ebc51f00ce15742c985990bde1afc5fb85f10b420f5c1f7851f0b32164c2ae85f100ce17bc35f8bf707ae104484343d78a3e148c59a90d907ae307466283d519990f5e28f892f12560f5c61584af15cd0f5e11d8cf107aa33ea08ac0670b32147c2c985210a4a020403f81db0aee04541eb85f101ca106c20b80e90e1e2fdc0d687928e1f147c291808106c6149403f81db16ba19741978e0924121c3c18f8cc28e1f14a45ff43d78102148428f807f0a4a076c2d0859301c603ac1eb908725ca19ac4d484cd0a520f3c66444cd984a0f4c69f43d78a42147c03f80eb20d6038c073825300ce145c60189cd0456172c2668c13183632942a28cb1066a472c3a28cb707ae2cd2266c51f00ce0204290807f0aee164c2cc80eb0bda1afc52f41ff85ca460208ac1ff0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c63282bf02f6309215fc10f18ca168431184a31a86164c30980a707de05f40f1c6a521a90526027854e825b1484291860a823f120c6ab8486821f043c0968d0d041a08246788a391989043e0a4812d1a1a04fc0f18c7d01de0afc08788c5023d0afe0968d0d0a3e1494140838c823f03bc0248d3f025a343409f80370a42148c37286eb0dde42441c29315071234f41bf844d023e0ab4157892319b5078e0a48d3f025a343409f803700a2078c15f86eb05f2168c62180470d9e1b6c2448cc5050609140878c9701da187c255c5250a4600f42554489829234fc17c803703c604b4686813f0b46310c02386cf0db60afc37580510a4a148c02084890502043c07680f10066325c04a861f984a29ec00945a3857e1bac028812d1a1a04fc28f85250b463314020899d192e03c4087828103bd168e15f86eb0b4633c4028812d1a1a091464b899d007a2ffa2d1c12d1a1a28e466282452286325a17cc0c3019603444c342bf829223140a48d3f03c604b4686813f006e42440258cdb057e021c83542bf806e052469f81e3025a343409f9091009a244c69e41e3870a0e541c48a891a8105260968d0d027e042401b86250c26052417c8c9701e2078c14082a7021e28e43758cf1057e310c02380c921220cbc6578d4701d2142c0d981590296187a15fc12d0212189430981e3054e28e46788d0d0a3e149406f832f195e351c28581b30106076a0f1c12d1a1a078c15f8cae83c704b4686813f01d2168c0f18cdb14b22da40a58a850365168e2448cc519e225c45ff44898a3e14940ef438d8506077c66242f99a4e296c0968d0d057f0cbc52f4149842208346a285e919e104b66a3812d13a233c43788caf01a604f415f872f006e147c29085e51a8a083c0a48c7d071a42443bf82f91a82350c21d84fd17362e642af848885f31cbc0a48c7d029a4c620a4c72f0b461b9c17c8d4308764c8c6a0412d9a8e13b44e88cf10de232bc069813d057e1cbc01b85e50a0a35146a08d43041e052421d91f300b61b5463e844d01da0534520812c8de31bc44b74a858a16351a52dc179195d274652d872e92df2744612872f12de297e6788a5b8bd6351a4e8c97114b50afe02582bf13a2336a52dccaf192e48fc52f472f8e5e33c452d8caf12de349c61285a10b260f9c0bf922b192e297e0ca8c4294b71cbc67885a30dce16842c9896f184a05dc64b8aab1a860f9c84e8ced14be43524b7c51f0a4a08ec9198cc48e5f2a14397896f195d1cbe52d8c431a6a1cbc0ca8c7d1ca6325a542ca5b1886349c0bf8c97030a06546574a7b899a350a52dc0dd1cb1279628f852503b525be6938c250b46231436d8179192e350c2669370918b25bc69f45a38b46085c835461f870a1864312861f0a42184c6a0838b25e623122d1c5a318fa06840cd8c97195e1bc60bc8d268b47168c52d8cf08b47168c06180cf0192261a2d1ccdb040234d43788cdb009600dc28f85210b461b3c1c289e48b47168c0a08d4126720c94a0882f494b705349d386f18de2290615d8d3493cb0e3404c8d448de30ab43788c7d026a03bc08f844d0a42148c22a84591a822b2469e472f834a3f6c62142ed8096081436742bf8096012466d82bf18f9078e07381e3055a0abc63e8d35029606cc097834f0659078e0f18a5b14f635143388a411a81078e6a38a3913ca078c51c8a5b1532351498b80e704060b6402586190c4a0b540d9838d0a1634fc54282ed0e5e25bc84849e5998a0b64312851f0c262a4c54a81cd13ca060c1514a95998a0b64312861318ca0a9c54a4a99998a0b64312861302a2052c63282a7247a2a5614189e4871b0e140a4838d1513079c69e4a85850248d46628283149d29ee52d8d450ce2297e6a085091a8d296e2f38d46949f31940c18d26930f310c8fe8c2492e30614693496f81a230944b780cb188525be2d0859307ce48aa462d13b1a7914ae06380d318750c9e10c8970849b261c089c193032a30ca033c5930c2614ac34e811300ce093429583271a62231428f8a950c4a184c54f896f0aba348488d87d921da4d740e28a4f270d0c9e2958d310a56019c28f824d152a28e469d8cd114b60c9a428cc61065e317a295c0670a3e093454a8a7b153e14ac2ae8a5f22361f64876935d038a214408986250c26179c8db89e9054e060c5b34a7b8a5609340338a5f0aba148454c851f152a2a74326925f14f5297e033824d109e21443a283291a4914ae0338521049a2a6428f8a950a56157c54e452b80ce093428f8a951a7214ac54f8d2f14be333c0e68a7b863e27a252fc51f0a4a077c18d83268a57019c126851f152a16b431a8d2f22361f64876935d0a56071452f80670a3e2a5408986250c2640843e689e894bf0d3403385a10b26061c6b28c2d07de0f5452e4a5b863207344f44a598a42149410a81f69483056485846cb8d9632a24e6c09113550a261448a44932b0ffc419498798e6067c61b496f8b32164c2f7454f807e1494291809b01ee00ca28bc89117590936126851712de0c6428f89cd022614940ef854f12c125be126896f13ae147c4e6863521fe26124b7c517063e044c4b78d0b0a2e019c8ad496f80ce4e1a491c5210a4a08640fb45179a4a044c682892312de145c77a87448a2f019c08985171a0a248c41987448a2f189468285210c26145a4b7c0670651) (ReplayFast.packedGroup 6 0x34404980c3011a18943098cb3190233d46aa894119be405c6878b69055e06cc0a88c6914720a9c21e8cc90506277206ac8e5022603440498cb302b21dec06a49238a522a42472c0c30ef649a447241c7811a0d3429481c71c120abc63a48e58226033c0498ca70bd632ea3bdc113019e0344049808d069a16842c985210ef6248c4728507025a31cc6538cb1196e17a44a0845907aa24b41f78b1491cb034404988e49247239430c862306de11ca472ccb30a1235723bdc6190c4611b408980cf011a2394491896f12e21dec3728913190d25c6046852119ee17a44a086e51abe483c1ea8b1492df02341a689438b42164c1f7477b89da033c049805d00c2023428f85211286329c65885e912820cec22b892d06e62c545e0875706aa1dec2414943811a142c37289131ad1248e472811301a202341a685a10b260fac6408d491aaa115c6aa808d1ab2244e1ea843915fd239629085230705231609688a3873a4bca089cc17018606840d28c192282305206ac0c30365024e04980cd018e305483793128127024c06a80c323f9024e0638093022617ac628472f80a6296480f8b688a5702341a689cf0a8a071a049c0932132044a1b7c5210a46119a105c33b06dd044e295923f022507760fe820f04161cba087c51f0a4a07f410381dd19990236087925501191e4628f8525261e4964870472f8a3e14940ed8cbe8d9f35841058cca83d307a436746f181e21b52255c43b21ca4cec07684ab19410be602882f8811b043c28f8523240a043c5f9808c8227034c0668c1e8223115c02d408d811a069c287811105b202349438113001110de026804b19b90afe4898d4e8227147c29088bd217a2e6c5cc862f086d0446087811313ca0afc0884113810e421a088c111011a03544518943250e043c3788c4f189230f461c82110ce200e43978113187e05f461a472f809a1cbc6224113851a113492d81128de3044408785a10a3e164c29186f10f22324c0c3899e8f23044408785a10a3e164c2918790914705143c9c1431a251e460bd899e8de3065404643a783fa41ac8704111811a03544a1810f0b42147c2c98525118a4c841f68d09210e01cc04381db0222011c0ca87930de2327c1d38c568de31bc42c9810f118a3424021906101da16841f6808d01aa05fc3c888e518c51e4e3d3817f25f504463128613054e313c6248c4d187a30c461c843b0221035606a93288f23148429286cf21c2208499746f1806e00e462d42bf857e043a370cb9b0abe2e621b1c00902be28620a4cd612662354206cccf5065e343a046c10f057e03641b1808d021e31340a48c310c32188c370850b0a12311c3978c4908d21bc4622414997e6248a06cc08d021e147c2918c37240a2fcc65c88a31946082c01c804f008632cc1cb896f24aa32d406c8ca701ae052478e8c7301ea4184049879285230a04821414981ae1db465b9255196a147c29184fb0f22103206cccb301b2034460d809321310366451894101ba25bc0a480d923fa306a06ccca50096322c65c8cb3072e328c10580390a3e148c04782910d9e1b6c06c83668523495465a8147027632a46399043052232aa4b7ccb919660e5c62c923f183603444b78971027e05046548acd196925c64518ca3128232940258cb9041600e428f85230d9e1b6c8a18c8b0f224dc24b7d23f0f26228e5f98a3912dd0d8e0468363021d1d862cc85930a5e17ca1b1cc51057f48fc4d0408d821e1484046903f210e0e8c15f408d821e147c0468363206232c21b1c10f17e6043c397836302ee068c64c408d821e02343b08bf31146248e0c08362914751cc5f9836b18d2189429085250c2625bc410892f1146343c51c8cc9054e0a0c50648a38a42228c63480430f520e946aa8923168d25be2cc85930be1248e21d8d58826b04d48f94921829606ca3b0cbf3196502360468cb7011a1d8408749139abe115c64347618806101c1b146e19e96421a203c1851a59023620183890196011c0878593034602341b181770302315c4628d09210e0e9e021851f0a4a148c0398087074e0e9401981db194232740768c8d028210ec10586d486c7168428f85930a46267a046cc8b1226032c20185a10a3e164c29183ed18360d8c04683d301560e943708cb50ec213ec20349138a9e069463948c58a3e148c1b3472f8a3e40c2378c43b260d1bbe86b89208dcf18d42d68adc8dcb1b94228845518fd1b966a584591909187e0a591da8a9f014407e84aa899b142c6b442bf87f610046a4410f821e31942668c97057e05d465742bf857e1b9a266c2bf0346310a15fc2bf18fa013c0878c650a9e187a15fc6ef1a7e013c0878c650dca350c15f84ed007e03d4830808b0126309426680d101561b843b093551a7a079e1cf81e68ddf1b9415f85051a8d187e64b861f032632ba372c61f195e1bbc64b86e5032a41bc62146ef8c3e32bc0878c6502921b9e0ce8c428dcb187c28782be8c3f043c527460b8c32188c028805508dd078e2d085930c26078a2d1d22917f22e9c2568be883c706040c183ef03c5122602791ac871b05541d4849685f303d483042bf9a860afc64b849d0b42188c251810f18ca147c2c985250c260be492e86a503be060c6628caf09e60e3217cc5a10b260be41f78d430c46128c86a438d97aa073451642f9821e31940c38d26857f)) (q (ReplayFast.packedGroup 6 0x1e403b82fd0d751b2e1318b6b0f5d1aee0208255039a35dc77b468186b2204c2ae855f278e202208ec11d0f2a359a08ec31f023911be42c890887b7006c03c90b3278e07cc15c83da823b1e54237811d063a1a0403b807b09321b2c35d807900ee0bf400c801702e61cec3af87ef05ca1eea35dc01b00f207d435d866300ee0bf400c834102560b5430b824a8f2b1ae435d446f8d761ae4237475f80ee01d434081b3002e02f43af882511de22741728163016e36e23afc75f239e1354801881d0e7e3faa3afc82305ca1d7a39dc68100121354453446fa2ee1aea08ec31d0d76047432f83250f29047618e807900ee0bf435d811d0d1e01ec2bb85bb0d7217542f782530e761eec3d6846f10c6206441b8ab50abe15223d6c73b0f5a460440b47bb80f6047403c85771006202c404855f1f211eb6954910e8a9708c42a547058c7a470235dc359023a24ac3d68705039a1aea3d6c359023a24ac409831f063a20cc36688668e0b0d6440982551aee010477c46bb81aa20ca354c5bb0baa17ba340c3590d021aec04888d88d03047403b804100f21a8417e86811006202c3dd87ee8d0335dc03c80770d420bf408e8681123e209c17282551e651a0634086a106b242a441946819aee010482343cd8a32146c492899d12710ebe13189c686d71aa438243598fea0d6412a836b133e192ca4087e90e8e0ebc41888c50f7e248c42543af86d604741d78681104d0f2e8d1881c875f1fd44cf864b29021f9c28c85b10f5a16ec11582550fd21d1c385836b1aee00fc01e83350482069c0c883af007a010c1f7881b079a0f2c4b8481b863e206a340c31f01a90dae6bb87f504aa08ac2e783590d0201042f088550ca6251c343811d0b76247c49985b10d9a073429085d306d6218c77c8efb075e0c242d448558fea17841ac94810fce1c2c9618947023a247a365c07900ee0bf401f804310c620643658854903f0d547e1457f8c96415a1acc3590b662684436881f119e1fe4325857e90db0d641e289a1118601ae0358019002e00745fa481f8c72207a1acc9a106b203cc43685c11187230c31a87f904aa50f45da885505b209c41ff43599342207c7fa87d11fc2233c1ac87f8933b16e44ce49a18fea461c3e88fe12902192c4cfc4eb114d1fd627587f4933b01040218e40932b0d5425f896e930f0b645da45c18082010c2e0854092e3010c7a8496fa35e439c7f64135809204d24b4c3bb2665253e2dc853c92470b641ed491386320352472c049228d236e0e691f4918b0b8419848a38a324342422c1a11b49035606a934a8ef7099c3168a8c8ebf06b4767473b8e7620b416d88468e770b8417288168e5f20cc13789948d970b94713452b8cc2489a244c84b04922192237c85f023a219222bc845023a212a1edc26f07fd0dae28c87ab0e0a448a163d1590cf90b0e31d90c8849b19a4079826f0895071e1aa8fec823b190473a41138e7649ea06ac0f304de25a202fc4e909d6225a02ec4e309d6226a007c5af2569002e049800f001631cc0c28c7a8017003c00580930302061c655400b801e0b0c00780930c4618940838113049a188c31281070016003c01e805d018616840c28aab0952017c06580c901aa141c1d4811d0bd21cbc0e3819f193d071e046834d0a42168c86a83c50c0e418402a894f00aa0234077844124d634a208ec19f191d017e08981a11869002e007811d05860b1c0c28c3f001e017c08e82c3058e061431185a109522aac06580d5001634aa06ac19f1935002e292800f0a3e496404680a7038e04b42f480d518da316c9858c6f0872002a06acd2901de115c06a42c7812609361268c8a8587024c0bb817f1955047600780c30c4618940899141020d017e3118613001e029c04986250b26017c6538cb518b2032406b80ef186e32cc1b78113038e32c4083816708ae05fc35280d480bf003c2d086230c4a05dc55584a9020e044c02f811d1892115c161411d889a032c0648cf519ee04b422b8cf280bf018408e82c30196032467a81c700bd0b0e61d8c45118a4c6a08ec623001e029c030861906d611bc02f80c9186203bc62480d701a9044e01e85250a46122206ac05d00c2023428f843d24d62e0c87282c717122e0425785af0c5e1a5c82f83da80bf02341a68cf718be236c67d80ef21ca2e242588b80801f044c06780d511ca071c096800f19e631dc67b8457011a0d342d0859307de244c67d400f91ca03540e3812d0ef6024c061808d069a147c29085e9023a003c1568a59202e31cc65a8cb9125a32c422b8bc114722d72007c941023a23942f480d5038e04b43bd809300ba018402f80c3011a14ac80b8cb5194a24b4658833b08ae0dcc161875f001e4cfa295c11d0ef6024c061901718e5047647280d50ef6024c08e8b6914b217a40e3812d147214ac2f592ee8a57147c2908a93152e29f42958148823b2da452c86cb023a42c20e3c6190c46228c237411d96d229642f4808502a24bcc51c812d1246047404686250a3e184c6428c8918aa31d463c81c7236504764b78971023a33941578d1c823b04745c24971811a147c524843d1aae31bc9858529178525be68982af19c1248e046851f0a4225c4524896f241e248c6b049718c4a184c153851f0a4229bc53889dd0a5640824b7c08d087a355c9858a7c91cb03543bd8113019e) (ReplayFast.packedGroup 6 0x1d8e17c8937063e1d8c1b889188ec70be449b93cb10fe00d401c884a87bb0be449b831d006a00ec3b188291192108c31f91d10eee43b43b28fed1232190479b887f076616dc1ee476385f224dc9e5887f0b6e232417c8937006a00ec9e5887f07660f743b18775108e18c4498484b8f5a2322423c42323a10be646485b5006a00e48c387d90e16090c1158806802f005c17c4745802e1d1241bc01714d120ce00b88fe86f7005c1bd4609802e1822032c01700c90f1e00b83c69063005ca2e4785802e1e123cec0170f39162600b8588905f005c9e4482d802e4e8220ac0170829209e00b935882e3005c0b84825802e434a37ac0170de9208e00b8e1e8ea7005c3a94821802e407a40ec0171fb90d1e00b83469037005c4174819802e419240bc0172369204e00b9200901f005c89a480b802e44da404c01722591ea600b87a89007005c84747ff802e418a3fcc01720c115f600b857c8feb005c8124033802e00ca044c0170111044609d81108fe709544c547f19b2608ec78747ef81460f0a3e6c0170e8a1b62158c68905611886311861b0c42185454747bb802e0ea485742398ba608e21bfc15706fd180633f860087fb13b41fe47b98ca238fa3d7c6830f7105be050816e889318ec22447258b5e1c923d6c5af17c11e1e2d787868f2b03cc80d420b870e082a354c6b90d5109ee13d92808ebf03cc8c946d981e61b6239dc0f3254d0a8e07982a2855303cc15442a581e60a92323c0f30c8d1cbe2de914c8e5b0c64a44471781e61f3235dc0f320311a066ab8ffc8cbb18f44e445c18c72438a2c0c5b91371152631992ac8a834acc7a442238076498a00cc017075a088c865400387a2001c36e80ab0006003400c42ab81e60aaa244cee3033a381a237c6c70e66098c930858106010b5e16b82d102024dba021c1ad0085115e743819f1c290ffe1ff84b1095a235a1ffc8b9097623ea1f5c06f00aa0144039860f0c2a2bca1edc4d7117a23021e6c06f00da06ca0b7c017046605ba1e5c2c50c510a9e07982a686ff48240d9435985760bd216fc571221909961c88439000d07d600b8e5e83d300d40f4411d806a031436240d582aa51ba03dc64b0ca62f9a03cc62d0c6e2e4a03bc62d0c7241c203ac0cd26e101ae5d286cd1355010e93d82e524cd010613082df0e0900fe771832f1ee900f641082d4803700ac1de942b1a11006601d83d1071e457200bc043002e010440140178086202c00b8635008600643f88079003607cc01e87f30d0247543e1922c8033005c01e80430fe600fc00c826f07fe202c16c862d0082200c88d87d70fa21f743c690030e8e454c1998809045e0c0430286750aba0f6c35e81ad0ffd010e0208255002e00f400c804310be2ed416c83ff04de20dc1708862808701041158255002e16d402190df2236247a021c0190fa21f74801874706020cc412f82d907fd01060208043003216e493e403f80320d644098075078a095401f806b125501d61ac8813003203cc03b807500f201ec44685c1217e095401fc359002e0064140803f130e1cba01fc017007a0d6443388132542213a01ec9130031005e00c80f3007e0104881811d10ca005c4a3848911a9005e08e880f003209bc1ff82d9232e047400c8017101e01ac49288870b5e0f3439f8229115500763319100802f35dc08e801901e61704492835912a216f400e803d04ca175406a8689002e006c0fa85a9063208da132c0410086197467e41f5823a0d644a881f50d7a243413288aa807b04741ac895103ea1af448685bd007a010c45585e507d609961dd84c711f107d608e801d1156005c03a80bd101e35dc38b401d823a09544074019803220b408e8019106218b43f7801d0fb21c5411582550795007600c811d22e620c200cc35900ee01d403c807b05fa0064409894d05ca07d42ae801d0d7642fa0fac11d06b225444a682e50c720994495899d03e909961ac82e50d76204a0fac359023a25344a8803f008624fc32688d90cea22443e18f7d1c5a1b1c2208692803b0104021894e803301040218019129e01e403b82fd08ae00741328933003607d4405891f0b5a1cb4423837f24fe218a1bfc663064643ba132c80b133a247c88d87d90e164b0a00cc07900ee0bf422b801d1016157400c90fd123d0066405863900ee006400d8041008601e42dc899d0a82233c0fa89330c1e185c2a4884705aa0b440958323069e218c00484bb21c5007600e911b0fb243b4132855d236d099600e82e50082010c13286bd1d890996172801d22361f5c3c6871f0fb243b403b8075002e02f40d98eaf236e3fb42b2856705ca00fc020852919fe38746ed8d710c0a099409e80471fce355c36a401d8082010c00e894f003a0b941bf8901100601dc03a8019002e02f40d981ad1d860ccc3a08da70e6604a43d7832310bd0dfe17285d5007a010c35e92d91efa362c43e83d51f1d00761728075002e11bc35e834f003a200c05e91651141007601f8e2d00863df403b8019003a01ec4ce849506fe3e3421e812b22d622d2237c46f05ca157431c873b0ff218e423f473b9aae0b1c917445780f201dc17e811d00ea006400d8041008601ec407894705ca1cec49285b9133a14f446a854103ea24e42ae860f0c2e152422b82d502560d3c48681b30932355c0d68ec88e7704744a382e5101e))) (q (q (ReplayFast.packedGroup 6 0x2a161fe882700520cac060887894f73eac27b8ed694e329c427b84f91f9d29c677684f51dd129be20b8411011114ee042853a94cb17645324a699de213dc7ea484390863bbc27d8eea89e313bc27984f11dcd29962ef809781ca025a52fc4ef09e63b5252dc4ef09e63bba466c5d91199293e2ca859d0be52446046834d19a2339c54589110369292604683d5079e309a520ca41172612bc5844a41895a12e459147618b32164c3b085ec919b177c2d4411d919a233c07e811c945b0eb41d485f0941b0eb41d485f493cb02341c983871aa1230617082e513b518c63198631144121ee460890306aa21ea4e8c5c720ad273e1d982f693932c841aa8bde938b49bc2f849b987f60fd46e74893912613c42798eea933f267c70c487d8346372a422ce071d06067c753479d8012057c58143738eae0dca371c87d108a066c37147138e261e72498c3d7015a35a2433c867126126de778819d1c2902b641b90d480070344001401b815a006a16bc62705ad24fe6d48dc883f307e449f487d82ba21f231ac5ad0c69212e26b884a81cf039c964435d87720d721bdc14b216107a63e4837a819b03340f4483d8c7220f24d0c19d1c09267e0cd819d1b612676778819b1d0d26360cb819d1b7d261e195848892e351ec26b89b692bb3cbc1418efc92a30ffc460890f096a23c24a7c60f28d900fe01f8f4c873f0e7c1be494d9cde06946f9494b9be60a0c6ee4947a706251c26f84db16ad251e5b084e5176525166c383d307aa3dda0ddd2e903760b4249fd13f03f609cc15142a1854207822c6c58d1d220684730458d832e163249ecaed15e212d457d4925924a3f1a49cc17d225d219e0ce819b1b691f3e43387ce926f032c06b8de8926745040c449099212375a498ce61034a3762495c6630649034e7cd83d11b21031e06980c6924b1004707458d83363942088c58d1db1034e069811088af115c75549239dc64584753491fa47e062248ec1951c0d24660b1916692273d7c71184411ea5229e4538e94921b0c2c1924909833a066c6d94095812a02c20dec325046e09e40de4905a25212a2418c5930b420f9a150c2a510620a82083c6250c46041a480c75305490e961d2939891ef021c47b48ff84e60a9a47cc08100fa125247bc083092915062a08f7291e7470c192467d873e0e0233dc2db14c917e633d85f90cf9027e04f80c091df3d9c71882831e1123ae6e884011dc91bc609e86f091b3013402580471bc5233601488cc91ab0664701400787aa001a467c02b1f0d19be3378008919b00b40b948c98b2e49e2083c1070ff11b8e0ce8da2801b10047bf4007800e1b8c01d86d30dba0f549a9800d22b91b8e36e9288823b1d6401940b9823a1b8c05c421580a6085404448c381b6248245ad1db1d2922ae75f8de903323992453cebf03263992452ce071dc6066474140c7818e37140628d789147127426048a19b3a06740cd8d9a818f03340638d72913b06bc0d880888c6b446c31a921c911b3a7c0cf8df4822303240678d6e8093012408848878a4a164c3128e93054d220e1e793448daf023c19d86d682530b2409443cba08603cc1e5487f90fe220c10782011e4d220e43f8f1b040a3cc243fc2030422083478f45899e52080479942e38422503a159c2770b1104ee17182b3027619da163c62d05ca0b1c86f43cb88ba0f2a43ec197108b21f40d1884490fb36dc0d28e4890db37a474a819f1cc9219e1fd83f51c191fc6104820d1dfd000e1c7800287371fc47a14301845e16d41cd830090cb0c9485948638a2214340fac15701d207d2430c5b50b090a361cc82110ce20a3242fc78d1a452166079918890ab3c447b982831c79213e029821901111b2e365870480d7288c0358ac4909713542688b5a8ddf135c6ef43fda1b61bbc1fe8bdc908f192c691483f82da200c18b483184e6076a414c427056118261df8608900f18c441f452d8c5e1e043c6852d0cea1fb60e282d905451f3621183b306aa47143bb879f09ea1d9c1ec477786aa42e48e24763a05a14e480a472184c6228a29cc56b0a711c6e06893708daf4dd41e892748d47014c0db88268c0309bc15145b784360a8a2bcc3b30d3212dc96a45718ba21802223c117054d025e04b80b083df07bc2b8945487bb18f40e689c5220a0dae4ae871a85f300d401d8d971b0a19c46ca42858836458a11ec3190f9900e601c85b5050a233431b9075047a23ac27388a4847b0d3c4a54039919a0a144a282f911ee0dac048894b006a00e401d85d507ba220c36b92d9220e4114315855d04a6247490690fb04790f7601a80390f5a43a448e436b85f2138c47b42f98b7616444a585c705f2220c35185b7006a00e418e8861045e0dac12142f9a51a23ac2c8894b09ca2292142c2f9126e0a143088828850b15e417c893707ba23cc223837112321fb44188ab5007200ec01b8263050a1b2e39090ed1fd9111e3f683dd11e60be449b8831156a00e401d8037063e20a41318447127a15e4142872121da3fb44c689188af30b944984447845e098c01a8039006e49ec39b87350e161c7c121828b0bf215e21eec2f9126e00e41ee88c9096621fc9e5893110520b943188447063a2ad43658806888f0be449b83dd119212cc43f84ad120a1afc82e43dd87ba2ad43b1882904c600e401b88c9084618fc8e884470515) (ReplayFast.packedGroup 6 0x1894290852502aa053c51c803d14b20bb200bc01105e61414485870e80230bcc2908523073e004421f808d069a20c428f8521002e32e46598cb1079e0fd457b8af50abe2be200bc5a10b32188c2518513002210fc04682f30c32147c2c985210a4a005c35e85f100ce018c52483cf01c64964664852901b212342458473042a153c4978c9b093a2f7a06cd0bb16a612fc5c740638b261664008843f011a0d3441880170be2147c2908063147233244a08529125e2cc2045c9c90abe2c7a031c08d069a10fc00885930b3217c45eb8093262a13b401d85690eda28e41d381a90da5005e2d08623094602341a688311ab635441e783f51279004621f808d069a20c417984ed007616642d086230a3e164c290890b075a17cc47386bd0132190c03381fd0432128c0088cb3194a0e3c1e7856900961db43a486d30272079c658833b07ea018c26d8af080230d6c17983ad0c8608640fe80830b32148428f8593121617cc35e8067013210fc2768437070e188c473808d0c3212542398a4b002211044288187002e292404580d9011a00ec206876d0ed61b4c36d814326ea3082008ca4b011a0d34418851f0a4200440c38a4916122c2c5828b070c9a18b42d889d08023239c046803b027a214403486d50de21d54008855906ae153c524443f85e632dc0498513087e079c0cd8c86887f02346ac838f09da353c19d83f50d7a102c033876d0e9213a403142f3811a144435e82f30a1e179420985eb06de14c421f8cb5196232e421c8451170910fe2d086230946019c046851f0a4226a4372843f087233dc197894721762ddc25a85c713911b964888b8524b61b924d4c907122213a45c2474b8a3e148498146d1991206646274569879e1032179c5110d7a019c046803b069a16843118cb71abe024c1c881450a1e17942f584a31aca0dbc2988cfb128e42ec6a78de5041e479c0268d2d0da21f44179874b1fc226a483985689223168431184a31ac218642348d5108a22bfc5c084b717111bde03385210012057c560879d171a273c5cd42ed811a00ec65d8d6b19ce2444049813d07261bdc176482181d60ea44104bf38402334c1068cd497c30cac0cb8c9490df182c02a8051011a147c43a887b10de0afa5edc08d0a3e2f6c9788c62809310e40244907920e02325edc08d198614a46974387811a0e1c1c78d4897b331649a18cb0827b04f40a18c6097af250421b4201840608046744bd59aca13f46b04bc380e601b420e49078872110463548e7812632cc06b8ca690eb023428f8875116e0d544734793920e1e4c65a4bc1811a0e3c1c88d54977f4c849934af39ab213e465b4adb843e0a8a483c147028a32a2370c00902be1b823b1c0f300a61d8c3a982a291d3151447449038012240c2af890691ff01cc0388642827323fc654813918e523fe09b814318f107ce89f88ff03e50a6e14d88ff046d11f656d847c8b132bcc2c4409f813e16a25ddd40d0d3919e633c8968975319a416a4b9da04e0df25c1d3b90bea141ca354b778c9647e433b4b6b9c8e3e3c1418f1896d34d4428041fb83f607ca16fc59721ed07ee16f81fa94e713f484240c98192035c6fd49e1973a4892492c3fb21d5204e2358055102523ae307861508d922ee5398b83143d117e004815f117622fc5d4445b88be116a460c8eb124919ee5b588c10cf526e64f08a3091d70fd41fd8e0a85f326e4475403985f200e2477c8ef09ea2ddc5b44bb98122288a023c04b008e37825dbc21f03b12ea61ca805a973b13dc27a8ed297070b844ee4b779c660a0c7854b6d891e3bba513c9df05c2289a5b5c8c1141d29ce16d82e514e52da68ff8f6896cf0b6c1728a7c96b707342d8824284c3196c2e582608eb7192c17282630eb649924f0ca1713e209244f04adb88ee2b6a5a3c62d25a52d1622884591cf12c860488b968e572c844f082e1146115e60ae857884c3079413082db0e552cde3168639144d2cd62e58c829657104c2de83ec96430b945904b2981222d32590ca3105b62a0a529d14515c928de57c858714a51fde2dd87f68f7309bc15346738c5a19ca227c62d089d1c9e51b8b7a889f099c22791d68af73e7c22a8e76889f15ec8ea844f0e4e1ee213ec23304fa070a05cc04701712c562ca859d0bd9034e0698fa695f72a5c745447d967e11f45ab4af3840608347904a8f81e62a245474ae79d96386c1418eb495bb2b7423e8b4495bb3fbc5d54adb969211ec59f4a85952a12e425e8b8908f62a1254aca9515fe11f458b48cf919e11f423b8a26919f285423d8a1e8aeb1d7c46789008ae715d42b9808886a715941a98634959b0e8c9cc48d78b2a16742f8488981d2405a437c86f11ae21bc25c8888938b16f44e2486f897612f44374ac987160e647dd4a9f9ee23b7c1978f46953b066c7254a998b2e167c2f84a978342395a54ac47b08ee2c22380c0f70065094612887008ddf1bbc5df84e716d909461288439087638ba549ce3b1f692a462208e44951b00b408c4a8b8c7218dc5114a8981e64a92279c4f309ee13bc77044f39f7a13cc76f409581ca02521a5c3a3073a0d2a542cb3909722eaa53dc2171a0d29c66b48d6309fa32ea534c5190d0a098c9d68fec94bf4c7c5cc44f189e229c2390c6850e41210e52f8a7a8a03210c2804a5b94b629a240ec3fd103a2a122fbc5b50bed)) (q (ReplayFast.packedGroup 6 0x148c86a85a3078a250c0bb8b9d00ae1b8409e813880af02346b08c6f194235440a093448093000c000808d069a20c4045803b002235840018907106e0004046834d1062356c86a84fb00ad00ee41b80030002002c046834d03c500462ae88370006000400581a7011a0d342d085930c26241c00886a507ae497418e8aab0496015c2f283ef1492019c52089fb0eb62a8a008c003120e20dc000800b011a0d34312851f0a4a4354418894304fe19ac0c286bb0f4e0d8c51084b1142d000e0008003001605642cc8593093242c45164003801602341a68003080e250a001c00b0076000c6b2808d1abe0e44636843d0e96004461583d11ab235a42f58cfb03ba033c09a8c870016052c0009298808b052c94c40038016000c01dc1831a59000e2ae8d5f011a147c2c98c6d087a05040088c2b1ad217942f38d5919f60f440018b05021e081c92e91f51615000600585990b2600ec000800b011a011402480630872241c0c18d2a80c7024c005808d01321d2a024c55d001606bc312851f0a4214940c08185120e1c0c92c86bb212e1e9c50e8a1b0abe287a022c001012620dc005808d0092358421c80ad185a0f540768063030605d43a2804481db184c3fb40ad800202340248d6108720e4404984ed00162aac0c08c6f00c612ac1e7844d1ab604b448840498002024c41b800b011a012405680ed030605d43a28045087234aa076c0010c261fdc02480ad120e018a056c00b011a02661ea8a490a1630ba031c0930c4a147c2908b07160a2c24585864d0c5e15444fd871705b222bc33a40498002024c0058837011a06040bb8185120e1d1402283cf0092142c6984049801605dc0c0852109da148c5e08d5518d2326c99d844d273611446a4404595462c040b18c928003018c04984ed001602346af8391000235940088c2b009205d464f808f008a0f440689375219e1032008c407001500060468d5f072213b400580111ab2026461583d101a210343b6876b0ea21b6c00040998a4202346af8391001613b4291818102ee31b464f843d01e24394226939b08a2353a049c08d069a104c418403b8a12141c01d85ec80c7002c2848d688093357c005808d18da10f43a583d1008b13346ac403b8016142428383ad0ec10006000937518da023c0ba8c9e80231334005c08d069a147c2908525009201c4029805511fe002c4968cb91236076c5ae400b809223fc037807100e60044046834d0a3e164c29085250076240c00584fd1d26126447f805500a6023428f85211996483c294891a8017012400880d900161134248403b809223fc028804f0da1002e47f805513ca01440058053008a023401d8c8719c6353c6b28137040a0cec2a283730d890126008808d069a147c2c985250092018c049883107524c7404c91a1093231642b08e9302b6110465c888716ba234450d4099812602341a68607009220c41d4894300c600442c985250132468424c855d1d26056c0a78887020e05fc3d38bda8133468424c8561029e066c644409380c60044049808b8a3e148404586e08127018c024801126a246842b08cb9012645d46ad4093811a0f3c27f879c80c732dc04980490022147c290848f26a2468422685611aca1b84031808907522bca031c08d0ac235941c9803b0a421494099815502b6053c6368d19190e03bc10888e5055a0abc0fb8ce280930044046834d0a3e164c290861300c61b8405689430132012425d84ad120e1fac84e80ed030e1a92076c51f0a422fb42d1855f17c5012604c808d069a02b44a183c50022148428f80630dc2410402485930a4a148c309841106fa0514352925d0c0e061c0ef87f9177e03b40a4809309fa352c367822282932f64046414581320044290851f00c61b8409c88370b4604f62af90c5174504e65d59237106e2e4a056c0110a42147c03186e10132022e04584b9095e02b441b8b8f0abe2e42045c08d0a3e14843a584ad015a20dc04540ad906e290204cc0110a42147c03186e1196e13dc6af406380920044046803b0a3e164c2908d65197235840498bd5072210e40a28b99117e20dc5c68057173e435425b806300b6088c22687b31aa1018e28f852503fa07240ed8cce80af00242908b9b0c9a147c5cc859324ba497c1b14049802202341a685210a4601241e28831082217942f4866b064e0df4538879317e600240af8b9b1686354c19d822306da024c3798cb48093004402485e512610126008808d20821e7402483c900ae02b2024c01120821e74290851f0a4632dc6af8d5901260514024939b074206fc226852f0132338c100845e80af1484004815f17361e742c986130d4a092c18e806705ee2b02024c0110012057c046851f17320d4465b8d5f028a015c6a740118c32188c00880630092038e47f805500a2023428f86130c160364209801710ea052446384bf06aa1fdc49340d98c1623fc02a805300a214846b28ce31a9e0afc4744063802213b430c8623007a01263c787a4807b02341a6883111fe01544f280510016014c01d860b10ea0afc00b83cf0f2235546a480491901005e02a805111fe182c43a814900a6148444288810e9611e490740118c261fdc17980110a0a32ec00b801105e60dbc28285930b3217bc410841b0c321abc31183a9007a3ce451c821508e60bb4698904302fa08f45f0403d8c32) (q (ReplayFast.packedGroup 6 0x68c6f4439b9ebe10ec27686ed0ee2314c39e86eb0df60fbc7b083ab1ebe029c1e88e6509da026c75f814b01d21bd41cd884f043e3a54790849d1dfe228c2618283036a0f5431a439b87561bd410f817907350fbe37687710dd61b7c23a8f5f07a239942768f5b0a2a0e541e9814b071e1c6c22688b487a30f2c1e892e3034a37a21f1c1771b010f7e7af8f5d08720f5e7a98d0101363afc0a883d71cca03d439890352086092c0c184290a1a3d341d186f50532075e1b281d70c010f5e04d8ebf02ea0f460d08e9487973afc04dc09b034e22ac8a788a68137069c04d81971d2a3d3407e829912723d7427b81a71c463d7c288843b039d0f260598f5e878f22f4872409b9e9a0f1c0a7819d032e37a474a80fd23b6493c22e923f1eae11340ce8de9032e3a5404d81a71b0244bc0d6830b02e6128c7af912b05963d6a1e3cf4d1ca6065c74a400d801a37bc1fa8df0801b0fec00643ad88aa39b21d3c4f909ee3e12144c28913d10e8635c869e873f12fc855438f8876120a0d4c1a920a10e1e004815f039d0e162e7895a86e7192c93d91831a45096e1d4825a847f16d48b99283047d0ad65a388b084d3014488f42598baa4b7a0e7c1cf158208a44d290bd14c62e349c08b990a32272c5a14229973e269412a81cf1582002445887dd0e8e231453682770452269412a822b039e2b0485e823186320dba114cb9f0012269412a88b10fba1d1c7fb8a18839f42f412c82690d2200243e89003134a08c48529415039e05745c692e1160608a45a142698c5a002212ccb9f04b2184450c4259856a09645cf90bd24c21f44131900304d10ad613190bd056a2e7c93087d120064a8a15ac6b904ae2e82134cf4f13490966004904514bd095e2758b42839f428c85e86908287050c066407589d2002e0058b1900ea1afc4c5825913fa073c12b8b1a84b3002c3508b1884af178458b41cf80ea002c58c8591161e1384577400b80162c5c0ff8b1b00ea1af43d88a57039e0b844d3898a83ff2c5c325862d28ea173c4c54075962201d426b8b1a839f18dc57f400b8d1e002a03acb11035a262c03a8b19162e18b41fb4075962e1ae42dd8075034e073c552939f0d3e27f20e7c0750b761ae42ea86890f62427c03382f5056a47c46fa81a51ce101d635c8b11035a123c54a8eee80172a944c58b19001601d45898b170b5a21cc43890df0b0a1f5c3e887db0fba2c6c3c690030d921d1c3318f4f0c0a44045888aff035a2a5425d8ff1100e0d4c19a85030ace0bac12c84d5081101d64c58aa5162e1fcc03a81ff13f901d658c8b170c5a149c5528231050222c42da877307ee1f643e887dd214a01d438590030e8e1b7411f8f4f06621be41048269039d002e552898b10e621c452b8b170462414c801873f215a1f7439a878d0e52099c462862d23ae479c1708249245a002c12c825714e60cca000d17d00010dbe3ee87470fb21c2c11f87ed06610db62e9856b23c50d8e6c18d7f065e35ea1adc1db05e90d5e1f183df02910b4e169858c81c70fc407184e307e10d46079901086774edc92c93a705450c9e2dc85730bd90bde2bb85ec85e70c643af427b8066204c07a827a85db0c64079827103ba205c20f857885d32a8c5848b5114a90b5e5a2857a85a7450443342bf946e2a8209ec427083219a4966846d06fa049409e408d89d20232071c4eb01c5027e6be88668003000404f42b58002312a158c00108b50abe000936284ff000454740978002025a126c0011199092e0008a88847b0004532411d80020472111c00126cd086600083ca842b0004414420780020ac2102c0010499080600083c683f7000422541f7800226620f3c0010eb1078e000902283bb000436c4105800204120edc001056906fe000846483530004947418780021cea05dc001017503e600080f882c700041694149800216a20a2c0010c5104f60f78824827718b431b8bac827316e421941378b2e167c2f64135826204bc013807d017904b60158031077e15f2076d0bb01d9043e07e915f259a04aa083c891125103be32682e90ac619d2076cbd309ba2fc2071c4e9169d036624988a4819f369c4848671015b39540ce819b1b5d02662ce83c110461552049c091171500f601e8a9d15f502362758b568117022c43e8e8a8117065c0ce8dba80cf2d9c5134065a07a07ea031c63d14d1015e3138712800f12b400340498a0a347a01ec197152d00ee30d82d6802f18b4318401187be2b32005c6510275001e31d87cc800718ec3bb4001800201cc03780030932000c000800b011a0d342d0851f0b26184c06c80070d4a2aac0c1817907de241c84e801710f612bc45c400780020364001800b011a0d344378951128605dc84e4003800223fc00585990b26000c28485070bd9000e276800101c600f2000c00b011a0d342d085930c260004001800702b2004401d86a51556060c0bc83ef26a2468424c808b00ca20cc1c28c6f1ab630b46a88ca108821b5a01dc00b000e05640009319106e000c000808d069a20c486a40118016001c0ac80012055001e0018001001602341a685a10a3e164c2928613106e00ec48380110092015c35283d724ba0c74555824b0bd6077c1f7808b0dee35846678cfd185a29041c88481019e081c0034057807600440018907106e0004005808d069a168428f85930a42) (ReplayFast.packedGroup 6 0x177c2f585d90bca0bec1a88e93063201bc03681b300ba009403982dd06c20d5c136818d12a20c342a04359879a01bc03681b30bae014c03886b9121e2134225894905f60b840d68eb6819f01742f283cd00de01b446581b300e201bc17d804f00a2033c20840b78d7a01860308459087e02dc880816d06b102de21f834f00ba104c05b8021003e05cc3d883fe887f0d3c02e8413016e10fc3d883c907fd10fe1ac908887ff175c1ff84e109ba225a1ffc8fb11ea226c43b85b510821ff433f822b15010f0e037807308bd02de2c890e90bae1a2402e806d003e00940388073082617542dd83c3029215dc12e896c80c3116405b804f00c20ffc22e88ac87ff017403680730baa10742eb8071208a15dc12e919e816f02dc0278061087e227a05bc05d016e0ffc45b84bb08c90ffe347804f00de01443e483ff08c502de226845b009e018444a80b70ff51196027805d00de0144231d2990fa9116e23b84bb09223f5222cc45b1165112e408893b03ca21321e6c6630646112a02ec3cd009e01543e78463115a01840288459112a11941a788b300ba069421b84bf1d0d11960378073092a143222cc055009e1f3c454806f00aa014403988950932355c2358e851f96116444b446380aa013c3e7806100de014403988951152118c24c8d57034a3a12231c06f00e614343fb845f900a125222ec0b71021116e0278061016e2052225c27721f11046038806f05f6013c028884905b6369a1edc6c711610f3620886bd08220f6c0278051089622b444f83cd0dc6116c429816d113612c44cf445b80a2013c371889f0042007c17f81730f92134444b444b8822138426a88f10f92139c471443f816e2002208c3db087e112c2088055009e230425a84df11b9115625a88b68897104426f8954887f0f6c21f895509d6104221fc05500a210fc22588dd1172109c469847308e219a442b85871075112e21f83db0822237427288b6887f0f6c2088055009e10fc25d88c0887f22f41ed841109d6103221bc05500a209a42388427251a1f1423988850b0e19a441c4411916622b4208889f086e226c02f804f00a209a4946850910d6225425f899e886f22cc24d805c882322cc20884ed00de01cc24c826887b71afc1ed86b90867245c26a88b287b71afc1ed4411899e225a206c09111b9102602a80530ba6424a203c04f00a21b8a1f8c18d0ade06421f7cdcd033a066c6d643e589d634521f1c56b278d0b6e17082db0489039607280b087bf1abc307904e87af48bc45e4229917a08a21e8d27127390e0e02a812d07050f2e31f94168793129c252859d0c361aba1cdcf8308b239c21c7c5d503c50d664959082859f1cc40c74245848a41545184245859e290c122895f0d3a412c2cd8a44859f41dc4fa82cf148a283c171c5cd0bed0b3e82a8a31048a0d0483c4245848a00248258091143d0a0e26b8008848b135450742199dba235473f41b5835a4e7a0d4c76f1d9d058e771891d1d4d05460d484632339026e07e918c80c337fc0288db5013605e4030409b80a2219a030c1a11b81012e0da806101363afc0b1804b10da036c0a881b282c7026c75f804b036a21b41418e2301363afc02581b51d2a21b406d806124d23d7c7ae8ced0dd641bc36f93731eb503fe070926881eb055499c934922be0862061c15524b61cc407a9043206a117412540b59ca644ba025c04b1c46052c03088c3000a37a47a6892102464a6407092071eb63604799813f016a3a548048f5f0592162407f93511eb902d60a580611186248494c8f5b1bd203846c080b50dba0f2205ac04b1c463d340308123240e3ccc09f892102964a647ad80c31186001401b86e905c60914923921b1ec23bfc14089130a6a4cf2025c0b51e66340407a814b1e9a4b5c3989035030208641648d811eba3d7c7908589028e012c0b140ff818a00d407f4163806a052c03089212532030c06d8f5b1bd203fe6e180b2816b03d407f406187a2399403080b51eba050471180f5028e3ccc07fc2991e9902d67a6806107a2399407f80b524b6482c711813f1e6502d603083d11cca3404231845d028a03cc8218e23027e0d647994061879601847ae85071eb60f4473280b508c23d5c1fa8389009a3d7c27682cf1d2a05d499c8e23006e4b8c49b8f4d1ca60b242c481630a7d0b3e1e88e6500c23d7405a84611eae11342838f5b1ebe13b40d18de905960a0e91f8d80816b0f44732861f1d2a4b5c01381a3272a37a2030c3d11cca0184711925b00c2388c1e5847507be113427680b509060e441eb40b582ea0f7c7af8e95093a13b43be8719098206046c083d507ad01861e580611ebe11d41e88e6500a213b428688631ec20e6405a844d26763a547298f4c816b3d841cc8f5f07a23994276861f1d2a4cec2288f57073a02d496b40619ebe01846768e95036b0f2c0bc8f4282c70f4c1f1406187963ccc1cd8d811ebe10ec27686ed0ee2314c7b086eb0df60f44732814b01c201840b183ab0dea213c0fe821f1e423bfc0258283036a319c2938f5307ca402a0b1c06107a239940a58f33073636047af843b09da1bb43b88c531ec21bac01b8d011eb60e541c7844d25ae04bc91f8005212216243f882c905560b3c0b140619e660e6c6c083d11cca3d7c21d84ed0dda1dc439e8061071e113430f8e951ebe13b445183c52456))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2417291e9131109ce2b585b907c6455497493bc84bf09cc58585bb04be0e84586425f84e62c2c2dd825f10b22a8a139c2c1154609cc12f8b0c84e70b0455180f305661994347834f05ba189c13a826f04e62954174817121a90ba63bd8b0885bb073c0fd84cb04f50b0607982b30cca09c40fd827b05822c341a783b085831994079827103f63d62159caff056613a458642b38cbe44040e78b090c5a06b41fb898884bf0b04583825f13122c2c2c285ad05650b0616082dd1612157c159c2b31609097e58485830c9626241d79481138e27ec3f3825f01e601d418f8adf04f62bb43d785ab0d490b761598b0505ba2c2c2d6858513110b76584878d0c96348c4fd82b3160a1a9c17f82e904de16c418f852c85832c2432587e520b6173457642b385fe1a9c16e87e305660b0458542b385fe1a9c2029073160e0acc2c0862b01e627ec58482630c96162a16ec7330d8e0b741808b0a85bb184493d89fa85830b048398b0685832acc159c66705d108fe117823e852f06b4199846f0e8109ee134827b172909a65c982b1063e285c1348297157e010c98f81cf21d22e3a134cb9705620c7c50b8297157e192c172931f0c660dcc1348ea1171d0ac613d8b9506e22e3c14b8abf0b762e4c352931f01e6285a13dc297157e0ac413d8b9705c62d02158c0790a8d0a5e14b82b11ace0ac45c982b3142e268c35c85e1172d0ace15882971ff10ac65ca82b1172507d616f81f512d90ac62da89a304560a5c12a88b10fba1d1c4628a6b04ee0dbc19882e5142d0a5e14b8ae3172d0a5e14b81cf13460c745ca807908fd0a5e18e8b9504f70d3c5c08b9304f611345998b971346198c880862d0a6d09ee3168a6b05c2269c4d1426da3b2444c7f4426984c610d4882425985c2446206fc59f0b2e02ee06f80ba803f007c1764257803e09ea11cc01f064d04f600f813c825b007c09641f5803e07d211bc01f0ae5080600f881c823b007c08e4057803e015a0ffc01f120107b600f889c83bb007c41f416f803e05ba0ecc01f0f75006600f801883ab007c41941b3803e18220bdc01f040105ce00f882e82e3007c3c24105803e0aca07cc01f082903de00f882681ab007c41240b7803e1d4a050c01f268d022600f880280e7007c1a34071803e206a037c01f103101b600f881680cb007c4074061803e202a02fc01f0f51017600f90328067007c0194051803e0222024c0490d7a0964028805d00be49cc030806d00ca51aa036d1a12739019600f804904b2017c02881dd00c209c434480f3085617542de880b02921ffc35e83871536405c032855b2772070c15885e5051e2782032c27101e644fc0f6806480c3175402886b70d120964024805f0d7a017403040658632484a030c5bd1536405c05d806103ba03cc03281052821018618686e280bf017402885d50d6e012435e868900be077407985bd00020bcc07c8065061a01841a1811711924a6437140658b7a078c1a4814880c3007c13880f3046a08cc184803301f20a9202fc01f00ba01442ea81dd04b2012435e827101e616f4344880b085205241de805f04720de41b2941106320bcc0bd876307d217949dc405f870e0bcc02f946b08d60204042839d036613c202fc01f04e203cc405815501aa50440bd825b07d1017602885d50d6e077412c873102020a64179405180921aac8dd80490d7a19841c3848f00a21aac2de85a707da13c40bb91b880a3007c02486ab0c361af420b80512376169c11a84a3237205e40ba90170ae9014602486bd0d561984247804f89e60e1a024c319009e4afc024404fa57e175488385bd0bde17cc13891d3009e0144112919500ab296c1c34051803e09c415282a3043e045c537404f87a20e341524049803e09c42ea91d30b7a0124945831500ca4edc19d85a7274e0f8c151821b04ba29bc97282c10bd9012600f804904e203cc2de85d50d120c340b881490772013c32f901d020a10c2027c6890baa16f418681490772079c13891d3003e16f49db93a7054a0a8c07b821b0066097453781d501020bda024c2710baa474c35990b306261ed4187861b0142007c19d93b7052e4e9c1c082a506ba1c02012c19b1b9500862ea8148803f01b4010801f00ba013c028804900aa22dc476802508ae018425a84bf25c202da02ac04f00ba008400f805500a211ac28386e280930084024805c804b013c028850b0dc5008e07281888043007c037805d2532101a00fc02102e6007c353802302da25c2011c01f10a6134c42e402180be008c2e1815d03fe007c3d190ad0fd205cc353802500e60084822869d20ba0d941f5817f12d20ff2011c17317860172010c01f20e6008c03881d90d4e017401085e5105624d482c931f264907fe02e805f0d42177c92e405f803e05cc0ae805f03fe464412b41ff89ae007a02fc7a3215a1fa4839893b081225242c3884c80930154028804908d6017a0b9c05d009e014402f82690a0e033e282886680bf017c00f40b7803e21dc21b81fe80db007c226805e80c3237c22a88ec80a7279c45d84b50e5501261e18048803f0184029801f0819014e00f84328043015402985e50aad007e03080b70d7a01742ec806d003e008c0398021083a08dc0f1402180de01b4010801f036605cc20340b78d12018402e806f004601c41e680b7019e09c418c83590d1e) (ReplayFast.packedGroup 6 0x3eb469984391f3a0e8c8bc80a880bf00bc7d680ab1f62013471b815d207212740a58d3301f2103c82182b1087202a43988f9d06860bbc0eb404d82ba40e421d8062805f3ec4017861f1d4612740a592d724b6040471b84a50562110428e8f9c805f00bc2838fa909da052c226848b08c23e841c483f5009a017c02580d700d2038405087f5044a3cac7d98545081645c41ba404d9eda11847d0802f091611347d885071f5213b40a58d33018638dc09f806902ee02840268ea280d33ec41658d92809b07f403f8d33018638dc01b83f511060b2c7ce8d93009a032c8fe8dfe809b0e2402686c50a7e1d5c1e2937d1c5500be37e80ab08c23e847d483f5071202e4026844d029634cc82881510e6203cc71b803706f6012c06b946f1f3a082c3a7837f1eda00bc09f8068817303fc6c98109031e042471b80ab024e11847d0814b25c637fc2008f9505320b241bd8f6d1e56012c2c4813f048e492c05c41099a66030a055c14b0256187c7518027272a5192017cf6d0406083410882091e563d0c7d9802f1e1d02a692d87310496410a053c38b07223e8419f8f9c805f06dc053802f1eda3cec7ca40a78556086c69980fb090900be16c8027005e07fc974408f811e09ec25f8be8811f12cc25b8ba680d7087c29a874d2491018e24e827a80b339cc0d28df6806b06946f64015802a068c0d08daa802b36ec0d28e4a801f0abc19240078aba06aa001c003002a001c01a800f0122104c2de83e7015e293c83d8b14801f149c00a8003000e00d41a69031001e1afc2de90a1014e14643418059142627e41da85b1045e25842e88255250901667f687a10e1a4b0c5ad822f05d9003e02c84b5148e3fb43d0870d001d0166209809100b2284c7e983f51f99016628c896f16fe275c2d889ca806b000c00a80070a4e02443974015893625c2007d2c313ad001e293849b000e003c5628a230b5a098c31e8918801f126c0e78baf169a0ed44d5822b0ae1001e00a8bae8007003c9d2863d0a4e01640358003111e222c55685b1039a098c117803500c6448c561820f000e04341b5828a80c7098c0e684230c7a1c2438f8721050e19b459d4007845e07342d886d30dba001c97b8242800f001c05540358aca2cea003c08f076e0c1a001c52700b201ac211800f274a18f41d985af06aa12cc00384ed039a26540e387ad00061e7c01a80a908ea1d9c3bc83d90626018c20181ca80c72bac4a9826300c61b2c229828c800f16bc0e68007022a2b8202cc059274a2cec17291e9132501669d2849b00b2073c5d784b7235e1f6438592c3135501669d28995039a071c3c387ad0f3e1e840ae80a70ef21c3422492c30212275c18e818e801f4e94007825f00b22ebc25b88da80b3003c293849b002b073c035400f802a003c9d2863d00b22cf425a85ad02162cec34b82e50fae20f43c686051a45042e9d28b3d096a16b4085843d0dcd042e1638b3a80b316ec35f90a1053a2ab200ac00f09962cba007c423274a18f428c868307660d5425985af0e4a3f7c161800f0f2e1e7c1ca84f50f061de471484490626023c0858059122a00543bf84dd023d01669d28fdf0f3e1de439284b3084618f418987810fae0b0c1d9800f09ea100c1ca847501a200d402c91af0396254c27090ea83971afc28640598d06146421183b306aa16bc39293a50c7a12cc0078fdf0f2e1e7c161839509ea1de43c18e29011e11240858059002a1dfc0e581fd06261e043eb840301a200d429391af03c213842058769045a1eac2e282e709663c4a173d2af06122dfa116c1fd03c2016411686c309ba4f5419c848706ce0b9c7598f031e2a06bc9ad401581a200d43ae840b07f20fd43d5833d045a0052189c42309660d54224814108850c2635f85bb0bd9045608a81c6860f108c11782630cba0c1c39b873921da1e247f68441093d09ce0f581c2839f09cc0e74269865a40da0e7c31d201e073c1848269062613244d5431386120c4c5118bad05ca47a49c08ba4862709a418e900f0992073a184c31d1e890bee236862717510bde26584d515610bb617b897706120bb4189898305f61a9c048831b1cb625ca18dc98105da25e423c80f3097e18342a187d712fe1dd43c685b914490bee17d898486270c24187c0f30fed0c264bb898105da25e44ab82e5271e1f0417d8091130a1754184917715690c264c082ed12f20bec048830912f61094341898512ae146c2a489630cc61aba184c2fb130a26044ab82e505da25e42c889830cfe25dc2108091271e45dc3e08ab50a3644042a4866312c50c064bd84e112e90bb617d898505da4b6c4c142fb89d625d217bc97d09aa25d2176c2f712e60bb44be834f130a266c2d989810c9618b482b42f785da25f41a78985251a138c4bd42ed85da132c4bd42ed85da261417d82f712ed0bee4c0909b251a25ca17bc4270d1226043eb87dd0f1a1d1c7c5896304963fac4ab42ed89a625d2174c2b90c010b7630a860f06ee11a2160c3a71d9213d476342b389aa2df2125c669049509d623b8bb284c310a43f7425f84be073c26a8aec84bf098455182751312097c58382550a96007452a426184ea1af412f8b071312172c3d88a5503ca095411590f104c21c444fd86c7213e2c2c4588b0884e70c6c7fc42598c5a096212fc25f04e609d658684eb15d909ce4fd8273160a)) (q (ReplayFast.packedGroup 6 0x120a5c6bf0d42052c08d810702b20594569814113e1059608d814b0d7e1a840838165048a1b344de416582961afc350811b020e056413d830302c313ac5044159946a2b5c98f8bee820f041c51740338782169c30b8039091a03540f79251129e049c13980328027144c2868a4f162a056400941579efa0f546c5414b82961afc68d81790f6d054e4a28d891ef5052e35f8511029601f40a782d282971afc2898a631a2e3f8c895898681430da473180a082371afc822409181221af456240b7a07202dc08d41418bc20c02099d1db24b60622083cad124f61cdc38a89bb27b62d7a081c4e109c62ca2068c3e516c6138c5bf40c7840a00e205cc61b22f502de3138279020605c2051c0d1059d016e76d819d1c0100e601c80b908e23f8c14990392256047c0a585070652122201cc0b90d7a142c2828fe320724d340a0912b22ae11c4194803902a23b0c0ce8dec807302e428585051fc644ac9a681410bd640e435e847106524a3435f81070bca402409980830022455c39880a30d1613b422680f3016e0a940f981bf15be05fc46c887f0072031c0a98a9f1592016a0a9c4eb057e1c9c25f8540817302e40a9850f267240e20a9c09b207102e605c834f08e20ca206dc0db25c624120a8d38709d619ea05cc0b920724b8c0bc80588173143c946868b1fc60c1428985950b3a0e9435f8471020e00044cf8219017213ac1e782be82974d342138c0108d6119c2864141884e300423584670a1d047e04d93390a21046e33481fa820b0b9451940fb94ee0b845d9405f863205d402f406380c639b42288e6a81eb01f408c40e98e62062491f80e51b72067474440e58346065c6e3406d8342068c6d84061896a097a02fc2710bf9017695890290bdd01462658b22805f00840178893070d00be01085128057076c9ce4021804201440108271005610640f6814102ae0c544b681f515b500ae0749299202e052a010c02b005e00843af925b20de24fa010c021005e038c02e82710836106408d802129050176010802f040200ae2ef802101e6142c0a840218042198c138802b0d56469402e81750bf9017601586bd01ea210c1c3402b8056014607a851100a900ae010866304e217f40ba8117062a4a2c94c81530622165c0fa896d00a22b6c0f640218d1a03cc1388145005610b484493b102de177c2508020805700ac2ef8004805700bc079868d005601740a6822280bb00ac0798acf00921a342ea910121aa222405d899e80571a340798271028a0124567802f0ebe03ec2188349005600840a980e500ba440486a405d80ba440429d92990319017618681750a8100be13880f3005e012410382150cc210a4030806d00ba1fbc010405d84e203cc0178207009219840368061248a017c02e875f02ea047c2ef912e80bb2a6c10e9273232a0174404405f84e203cc151860302d100be082816104e200bc18a805f01ea1a341258181031e07440b2418f81aa4a6402a41818d1a092c1388315206e0ba40b4c1c302cb05a40324161805e09a2082c68d005e09341388315206e03cc0828413065a092c0fb8260820b177c0798150805f03cc082832d005d014604383ab07463a4c81d82a2805f469411a823300ca169c02f827102ca00cc1a5802f01d2055c028402fa34a017c0798105201200bc6d48ed082af05d43ca821d0549054e13880eb0282097202fc15301ea052c0ab805f0a2225c20a9c07d010a03d413885d90bca177c0a5815302360aa4134814d010608cc53d8e93234e40fc23541518d4a1b020a5c1170ebd03d613880f5054a056c154821d03a903d60aa81d504e205540a580f504b625b41128ada81eb05541d480f50302125207ac271062a1a3481b80f502ea054403f815502960ea4196811b02c2125c282912e83030d3c24c416182362ea20a8c21704260a8a0a5c1d9028308842db411f81d64b2208dc2ef05e2014208ac99716c22d942f08a08822337b40d18e98821b0b94509410b86fa2302084cdbf034a393a080c1a51c0903fe4c78f6a81f3142493440f18e5600345788b4f16c22d8c530826d1411038633d84e10e55037e25f84b704f5034604d87310321032e0a993ae80431a2401040c58016139c57e40c38186196201ac0351cd1030e21d8cf8817339f470081991db502d6715836107461432059c4bf04f502ae1908004814f156c9c4855481434abca1a85f480e319a417d40698cae0582031c11b0759017e102872c809b18bc3de402f8b4a037a00cc6792575004e00c80710a19001600980051cf6515c0d092e31d45004e0098005229e0442009c0051cf63a8c00981931db1004e75180051cf6067c0174005800a3b64a3c81971f2a3a8c7ed80b4800b00147d4801307f600be8f78dfe8027004c0ba8ea3005e3eb40028fa9072a13d40c08fb11b260f4c06893d726e1004e01780050a1a00bc7d68e37028200147d4839509ea02ac226811f0efa1b6c0098ea302ee4b8c6c98dff01663ec2009cfad1c6e11347d4839509ea03c41e34005808a02ac226802f1f5a052c7d8804d1d4605d48af8e3702ee00dc0a0843b1b26001412f83d51f3a0e8c95b40059f6213b41e280f9081e07f497180051bfe004c06286dd04ca016c7ce83990716029c1b28fb31f4215b41be404d8156057481c8fb1093a00bc7d6804d1c6e017c13d8fb1005e) (ReplayFast.packedGroup 6 0x15740908ff10ce62f945ee8475050a08da0a1c1db17de18b413d86670ba609c456b822f03b616d41398a3501e623f40259173047e1f643e887dd0e16400c3a3824110b62f940e481210aa62fbc4e0903106a60d7c84a839f02862ed2090d0ed04e22b5c117855d0bd23f7c0908b2684e32704115825503b616d41398a35063209c413ac36f230e09ea139c1db17de0b9445887dd0e8e5072136cb210475041608285ff134d09a654680f684cb08ec0024025834a0092059d21f01662c8a131c28f052904162e5865b26ed006600c810481a3006406840f1803203c2029c01900a5023e00c808e84c30064892425b8032145a076c01901d9093e00c8adc8497006454240178032005a124c0191121091e00c89e68487006486a423b80321b0211ac01914fd08ce00c89be845b00644da422980322ae2112c01916b1088600c8a10843f0064602421d80322ce210cc01916f5085e00c8bce842b00645f6421380322b52108c01914cd083e00c8bbc8417006460542098032274a101c0191821080600c8b2c83fb00645e541fb80322f4a0fbc01916fd07d600c8b3c83e700645b141db80322fc20ecc0191451075e00c8a3283a300644c841cf80322f120e6c0191755072e00c8a20838f006432341bf837e071c7db843b1c71071e21e84391c7906fe5498fbc836f1f1c9b581c2833f3e8c7d583d31b1d066613c93d2832f1af400241939d56068c70a417180c611ac005416f8d6a1acc2ce918e823717ec089c24502de046c12489db0226139c4ef411b822627bc27389ea822700640b78245002e044c1c38d57023627dc4ec85db22b248ba08dc24502260e1c0b7824909aa276a089c2450236044c33085c882df0064122811b022605bc33081710b9208a20b8c01913ba27b41228259144105be00c8a21048a27744f6844f1429046e08d816f09d227ba0b7c4e3137200e40b7411b848a161c08d84e3137200e426b89e2823709142c384e913bd044e4fc89e90492288a07fc0ff1c69041e35e834081571af40b683c881531a24371808b0c421aac13f4045803202aa021c4eb007240e40638471269a109c334928d0d4e1a2c021804508d211b409e937b0152143c0d3817904a22d2450282e51ec9011607b802d08e2031c946938b008a142405d8809105a482419581408177006419040458032031c23880aa8087006455c8a1116960c0c5bd401b9e0e3cd411d8d8c8033006c00c827b02360ec200dc11b117a132c00d80452796046c45e81710176006402184d7146902ee00c8bb3048a2fbc083938115a6044c05d8be682e34f2c00c86a702e209140df810682e3006402193cb031d011608d801b008a22f4308801902e2063e26a8a0882e300640218107176619040b8818f15a60c74567801900861c1a0c7c0190086462c5f38113036d05c600c9045020d030e2658386808b132c02240a1800628fa00dc0450326131400c801b01424f2c0618a350d7217541ef40c3a79605c2050c01b0032065c05080190d72184451a40a18036113400c811b031e1a840508a2f13fe09ec061848f103d063e00d818e832f0a04083401b832e06640cf81bf003209ec13182810d0a006c5f383cb0e6a49ea0dfc641003206dc827419f8332067c00c81b78d722fba0cfc5bf0d3e09120ccd0450d72010c00c94051469065e0cb9381008616fc00c8ad7074227c20cbc01927022b4a0c9c4cf0089063e14081718032041a0a0ced11ec60cbc79a40c38032046c340827504f5006e32085bf0281006606181710776170c531838f0d7241748228bbb02fe006c69b801882e3046c30881710086063c50584eb1479063e0b884d7035a010c06192e102ba298c30889f9053e25820b8c11b001206b406192e102ba298c0b88ae9053e27520b8c11b0505030e06190a90236010c00484d70565030e308811b02e21ae496d8387208a359c050848f119e06b47e18fd516da060c0c280c31b320f5412f41718c22298c0b884d509ae284a0c0c84b0ddd05c608d80090086282c51e89f30d3628020afc4bd0976097a0a0c36d0a9a2b6205dc66506d9011608d83868087046c1c384cb0282046c0228d5704f611ec08d8d5714c64b6c0218abc808b0504022828102360dfc12781ad0d723bba022c1410d7206b417281411d9e057c08d80451ce21a1c2dd85d51ace02ec0bc888c82bf046c7c78fbf1f1213ec8cd8f8c828306b40a082810236298c18e81cf1aae057c8cd82e506fe3da20afc11b039e355c14082e50236057c7604141835a0b9426b811b00862b146ab81410e860cca0afc24f1da90506172871f0f1a05047f385f9069a18142ae870514a5050614087810f1a3fb47f38ae50c9219341b68ab4820f041c0af8ad315a2050456b811b05ca16ec35c85d500ba073413d8f051aae093c78b415f8236057c0b7c4d7070d057e08d816f0012057c0e7416f823605bc7aa8be517de0b940e68bb117d607bc0f0831d1e020dfc0d68eb082df06b426a811b0e560bd40b78123063a078478081cd16bd05be18e8ec0820f041c36689bd020e0a742ae83dd0d9a07342d891170eb6094c35489c0820f0bfc083416982aa3ce208dc11b24461fda0b2c1850a2505667c78f8907a6362a0a5ce9f093a3e3a08dc15902960c3c08d800320190566271814a8187030c32c8a911f85052e35f814b063a))) (q (q (ReplayFast.packedGroup 6 0x2ec4f0409d8baa003c0268081009e017c37182c90cc64b84096838703521a240538383013a14ec1118615094902760d682f908fa374c0d18e8c80bf06a40279437009a0e1c344805f09e1013e007804d070e06a404e81e902360bd402782c120de039204ec5d5001e013404092e1070e06a404e86e3241604bc29d8501058202a408d409d801e01341c381a90d1202740b7817300be046c17a82c0813b175419280818f163f5c01e81350115017e8959257013a0932027ce9b09ee3a22026c00f0352129425392e1207210bc1e092d7070e4e54036824b009a39340d28dbc809b06840d18dae801f06a4026800f00be013c971805880bf0e1c0bc84f11afa0092007c04d0baa4cd42d3800f070e06a407e861f025604a4278404d80be02b40ba816d02d603dc0bc804d037207040d582a906fd0136056817700be05b40b581b3257605e40918175001e0e1c0d4804d06fe405c8ca8187010245e485b825105ae135459f404d815a05dc02f816d02ce05ac0d992bb02f203dc0918175269a003c1c381a90baa1a240ff804d0292128406d8197000a1aac0cc811b0315065e47781132386065c7ec82d6809b4d342dc82a106ce23cc4778251048a233c0e58a1b009a28720d9c5d52532222409481ab8b4e463c0de412983c614ea056c05f070e06a4278906f015a13bc4cf405f801e0e1c0d485d50d12187c92d920b23b6124c042807d25be50dc27885df03ce10741c7829b00bd003e0d485d50d121e2c213852b1a9a03f4007808100fa402409482af038e0f8c860400f8baa1e2c0d4852b084e35341c38689124206ac0b6911d001d06ae1dd8ac709e106a624784270baa1e2c33093510352078c8cd81ab038a07241e081b301620fc20e4cfe3091d07162478fe30616123c21381b3017506ae81c848e8353123c21385a70945065e26a8a06832702ec404410fa76a0622065c0cb04c2043a0c6d12b149d00960128dab033a395a0c5cdeb033a0694760918d1ccd02ce0598215043a12cc0e6417d82da0caa039c3bf0776169c0c8818b101248fc0b3807300fa24fc43c933902520b140e1416f804242220b1c0f1038d05764ae8e2082a318141358ff1100e0e4c175913c823719ec0a8811b0042175459284d50cdd046e16d88bb048e044c172811b1499012e458804a829712ec13d40938d7a024a0a3c6bd1771050e35e89cc82731af459441378cd2095a08fc64b0caa002208bcecf035206748a18df4821f139c0fd41099ee20e547b740eb81d62da2062c4e90189032e13081f68037006c0a0818d0196064200dc01b04c60502082c9d504062a2c8b987d90e2a4f6c5be40b98d7a02e4357410184560dba07dd03f074a043a04cc5a7005a00c48e18533013103c62ce85a70cd211cc236848b068a21a432240ef82023a0202fc0bb108500be017805f2379038625d84b104f5033606680aa81b338140d18ea4819b142c0c9406d80da0422055c98d1d1e068c6ea409f896a4722026d11b22b20132029c11f10cd012e7fa82448013085c0048bd100a62b2c2fb800917a217345ab40098012012c0ae8053159626cc1af87370e2a027c1568865166a2f2204fd43714f9019e35e83c88097019c004c6bd001206b40258741066a09544d9406787922ecc2708b5680a726cc02981ad212a012c3a040538012014c0468bd080a70084880404b8d8e085c9178b8680831af4a1d85d50b1e1ac40208799229e47bc49140418d7a50ec0338fc1019a010430e817902ea17f402986ac80831af40b740218cc2198c02586bd004214448ce8513013e1632010c6630cc247c402580410cbe02ac06c84190a0e0e0407083190041038617a80e100c50366331866123e2012c35e80410cbe0364971805f05ea143433e87cf0cf60e6a06cc04b036202ac35e86630cbe198430e80d9062a50440c282f50a1a004c59591ef0cfa03c43e7867b0295036616f907b026d00fe9719143007d033606c816280cf058c8f888448097012c1c3402f863200ba025c4d10083010433186610096019c18c8197070d012e331865f0cc2033411a81fd041e08b435e825503ca012c9db9013274e3ca2066c6630cbe19840668a7d179226cc12a822b02090336316864911621f5c3c686750aba1f743a385d50cbe19844d38331136226b412991530d7a17bc2dc89ae8083198c32f8661019a198407781d90cc203bc10b8663046a0b84307910b0e861c7c0208139039d03be33080ef166e198c033910b1a061d02077c6630cbe1984066c0cd14fa08d44b3862d08fd033618c81f9035a13b4077821703fa08b417081e5019a048c8cc9195049e3c92077c0ef0092002a077c319097a477400287dd0d561d1c3e9910b099603ea066ceb90d563aea03ac0ef155a045c066804300e904863c6880704bd03be077800b09ce2a8208bcaa709c22a82077c6612202033655484d5154102de05b8038800f09b41388ad7000e2a1c13381db14f209ea003d3c302862fac1398a3504de2fbc1388ad704e628d407981db0c5a22c4326823f0fae07143c680cd05b2454c33a800717c903360ed862d11621f5c3c680ef04e22b5c11785b50fb21c2c12090ed047e0714326800504e628d407988fd054e045c0c1817d04f604840d58be50abe28ec8a9804d06a63bcc7568147019904860ed88b10fae1e343ec862d0096) (ReplayFast.packedGroup 6 0x1a4028807909d607ca03cc06900eb138c028406980d216d4054807504de0244458814304aa040203ac06901520204316807505c2269c0a1406989c6001c05080b1150601e40348b60816309bc05080910b6a26f412a822b04e90286003864b0c5a2dc49364091816a0c6405080a90c5a45cc3e880b1012102d627180a08163400c39140a18632015c31691730fa23f8400380598c96520402c84eb15610166171899680af001c5698861137901460288055801a008a028c05109c20152024c4ed00450096012811d0115000e02b8003009100ae0508058801f003c01540ad801e0432054c00f04b5029e0078104800f003c003402f801e00ba050c00f0141027600781028133003c0684093801e0452001c00f0005023600782888113003c09d4085801e03b2040c00f049101fe00780e280eb003c53a4073801e2f32037c00f1455019e0078b7880c7003c55d4061801e0cb202fc00f06510176007832a80b7003c5744059801e28d202bc00f16c9015600781f680a3003c0ed404f801e284a025c00f178d01260078b728087003c5d6403b801e288a01cc00f1355008e01c8023007640e400781808077003c0bc82648047003c01c823b007612240be800f047600ec4338039070e4b84011853b029e1402011c00f007208ec1c3804901d64b8401d8867008612a42ca859d0046140420e808704b9008e007902b22ea008a024c00f047600ec4338049029e283424c4049801e08ec02a40438d16185430d8427044500ee007803904763f6c0c6803b0952109c0c0403b870e45046be8b688073003c4b84021933e05e4036401d934242d2007c01d009200e4010800f007609ec10a82e11f161f2c3a3833704aa08ca01dc4cb007300741c34021803a0e1c26a803905fe003c070801d0076479c3ee8747106a008201dc00f09962d8201cc00f09aa00ec01c8b608077135401d8259009500ee00780e1155e012c00e8d570c5a50c201ccb4927f62ada019c3d3001500ae06881730441002e005802b03ea00cc024820103a20874170865104aa0cdc09087428067002c015801d03e9002e01580390016280c31c85b515fa264c9ed92cb0e21002e005807502e600e40158b2700c2002c03a80390056264c2da941f0f3608ac3ee874706622cec17082e514ba280c13b8230801700e40158b3b0016280c1728297165e00340198b26801700e40158b3b16a22974316822f22e61f448018fe5164e0814005800d007200ac2688b2e8073097c31b801d001e090c34987d70f1a0e1c0258f8b00a100ce9fd825e8057135c3f0800d09c613ac578402983be2edc2dc85f0804708ec2f640138c9e19cc8ac90de801b1a2c01180f7036206bc9a68029005a0074009800d0072031c213866902f63f8c81c81190066071c2ca817902ee026411b80fb0a7a074c0f680d505fa122c015825104be067c069867100862eb2009c023272605dc970400d804603dc01692d7001a00740149395002605e4195801480270cac02c400d803a008c07b8029272a00b49a681af036211c43e9816d02e64ecc037808925ae02c425284a700da09a430a80130a12142c01d811b036e00ac8b4800d00c605c411284bf167d00ee01180f7035e4d3400e87d302e64ecc0b684a7094a185400985950c3600b423892d700de013c0f8803b0272139c049404f84fa0b5417e9337238d004e2ce8595002602d406a92e7065a01740f5827c807700ec065808d09d213ac2d9862d20ea2d52019c0b71fc603dc21381630071008e01980231fc602dc9a6847101ee041c94680390cd2109c06381c701e2410c027850f00ae413405d8073065606ea02bc07f0325013e01c8505027900ce01180b7269a3f8c07b85130a2212340e3803303a60752011c02301ee00a40279257004a1b8c0b680570a221af4195405781ee00a402792570046033a027c5130d7a03dc014802301821b8c0be8024807703140054023a4b600ec07b802d1f02143c28886bd065603dc014816d2766008a01dd25b01ee00b409581311f0205342878511005201f405e808b010a4d342f5804f007645ec1b0805b037e097c0a0854102fe0f541b1404f8fa61a8c3dc80bb10f1012e00e8049801e0e1c02480c309aa07ca024c3870092003c01084cb07e6132c0d68281030e107c13d807907ae12ec3eb87d10fb61f743ba878d20061b243a391d106660cd4106804b1aae140c222844309aa035c4cb889902a23d3a025c4cb138501261c38021001e0124265818f09960a5c17289bd02961702024c4cb03ae08cc0da82148043003c0278387035a008402482f70646046c709804a80930084027838700ae0c8c024815f12d613544b2405785ee0e1a010c38705ee008458e404f870e175402784d525be0842027c213098e08a2026c0770d25007635e816f003900ae713802a8083104c11c872e8057054c12f401d8d7a50dc1928040801f1754344800f00821af459280b9069e0074307861d0c36013c28888f711f200ac033919d269a02d4289914102d2369c45083ef133e046c22082a504be05fc026404f8baa003c592861b0c3a183c00e834f23e2019c0ba81790bfa0104344811b06b6399c0d280db1bd501361ea8d75033606746b6400f835217541c3800f025a0134040804f200a015c02f86e3059202742138d4d03d2081c0e383e308ce)) (q (ReplayFast.packedGroup 6 0x6c40c2926f0081003e68880228013008c02a8011091a0214011800d004600440a7848d08ea06bc03e8083002e01a4007811f00120ad42ae91490016037c00a825d0be90026011800f002e00440aa815b05e6123400484db00ad003e00b800f0022056c137815505e6001c009804327f6016a009c0230b6a056c22380f302aa123423a88b10fae1e3400e855d00d61c5c33980130096193429c8072803b008c034814f035e452400580df002a144a00bc001004600442468475048a01dc00b800700de00ec327809f0fae1e3433b84d90159005e00080230022091423a864b002e002c04082b50aba452200bc001048a3fa43e88fe1003900560118505133900460118001035e00441228017002a46c4005800d1fd21f447f08021004600040088245002e06bc00a91b100163fa43ec8765001a1454201800f000e013c26c86ff00de0d343348125005643744758538803b192ca4080010039005600080230022091400b801500163fa43e88fe1001a051c010c64b290200764ad84df12b1006600084e31411005601181af0029005e000801100f20142008c0170045003e0118011001e005e0d7802300aa01a428840158826143a008c023000206bc007808d001a0204288400f8046000423a848d0022044c046811b048a047c00b86770f861b1c45881d909ca003a008c023002200340344011804606bc0a7815502b60bcc02f8923007e2292001c5b30afd00061408019008a01540118281003a00049db90970032000c00a859d162a0f8400892d9001602cc1728156802b0a0400e93b7212e006400a80210016008c59581650009008600083c5016600141728159030a045a00ac023050200049db90970d1a00540018413083617742f192c7001602cca34809703de0b940ab808f1f223ca481f871c803b008c00c8001000601d42fa401980aa006200dc80d000d006601180190502006c00084b509c602a431c82e5134e00e200dc00709d6024a000c023004e008400a800300520aec018802d0b2e16942cf896d0002142c006808b004a0074033801a805b008400a8029057600b400a802100520aec01882b7050202ec837801d062d00c601380290042005415b82bb00060a0454c920900624b0418b9141003900c60148027050200840018a99002a0aec05d802c8053008414090430062008c014841b082620242858004806300a4013803100660c2c011906f019900ce00a8027005200c413b81dd002a0a0442a92e905a219a403f4031a0de01747a48f73065e42d406c40298006009c0148a99002a00b40188277062e05e42a04031850202ea016d2c1007900a60248003004e008400a82c910fe00d40148fa51e7e3dac7d78e35008e37f40648397006e04fc4924029806a017418580ab0046000c01385f5004200cc01a8015059251540c2800d138a006400586390b6600a42e2809d00460064003807b20ad00a60118003004e17d400682810be200a42dc803103c2021c085802c806b008c01a81b1017d00d601a923f032100d602e830b123d00ce013802101fe00cc02e8ae701fe009c0ae830b031248fc0298195065e3a72019c02300060054164822715320b140e182cd0bea235c14081b101f205e40c281ed01761a3405f8023001a029403f813700ca0b740a240278046008401a8027036200cc0c1825d04362dac01180270502069c129800d003241fc02640338042009c01a803305220082029c94b1b3d00f602e8f92804f009c011850f0bd61442013c021002a0a040a78027024e046401e80dd247e24ca01ec0230042009c230800d050226dc28288c1005b0274049402780423e04013802d029e476c92d8035050204cc0878f41015e2b9c817898c806b0a045284021806a008414093be806b008c010803d0832005401a8003001a267c077850b05720af45c1807e807b00d4036803501de000c2fa8021002a00d402e816d0502486415e803d261251ac03f403d804614244cf40358502008490480be804300d40108281247e47bc06080bf0312009c07a4035a29e0082019c0e701fd0086011899f03620054140800d004201b40ba80ff000a03e403f92e900e10056030803d0502046c17a8015006a044200ac015007a0a0408d82f5000648fc4e28f731ede00cc6c14015850200f47ed80230092003408d82f5012a022c00a80531ee9025608d82f5006b008c01a809b2672143a029c1b101f2036403f8731089a389474c8f7102124cea01ec02308260a0408d82f5007a028404a805281434b8c04d894d004601d600684130016037c04c4053807a01d4011841b2282014a03ac023001a00f4209800b08360a0408d82f5003217ac8a08da70146243406f854080cf008c209868d047900f603080230502046c17a803d0a163dd201ec28102360bd4074803c80070a0400180a700061574033865300ea082c2b5821f21fa082203ac0670ca6000c2ae8ff50fb243b48db807509be2dd42b58b6e80eb008c006880c80cf008c001800d00ce18e43ef947480cf01d4001c0030046003404c40038aba000c05888468007008c0068281000e0284033856b09c2000a033c64d09c2019a050c55d014102c61ed87c281433fd442f87d68123046c893408180d2138c0b0401980a2006403ac4eb0431006602880690c9601d411980190f7d01e6275822080d3) (q (ReplayFast.packedGroup 2 0x1e007800100fe0264004800b0cd2037c00380890d321f449ef801f09c2018a000c0010022001c270804e802313ac00c400380460004034824500ee051c00184e30709003e0008023001e01a4040808c801f0264004800b01be2384017809080130024011800100d202040a340098046104c0048005001e) (ReplayFast.packedGroup 1 0x23001a0264004800b01be16cc0018001000e138c002869506321f447f080590035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31640 : (runProg 6 (evenMask 217) (s31640,get4 s31640 0) p31640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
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
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h22 h30 h31 h32 h47 h64 h78 h86 h87 h96 h103 h106 h110 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31640 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4228 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z5356,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u47 Z1995 47),Z5852,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2920 57),(R Z7001 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z170 68),Z4496,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,Z5481,Z1288,Z1288⟩,⟨Z2261,Z6210,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7261 u31 31) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5664 u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2472,(R Z6492 u64 64),Z2472,Z2472⟩,⟨Z3501,(R Z7512 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5232 u87 87) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1816 u103 103),(R Z5753 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z7713,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4275 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5380 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R Z7114 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4530 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1335,(R Z5521 u103 103),Z1335,Z1335⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨(R Z3207 u110 110),(R (R Z7358 u30 30) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z522,(R Z4683 u124 124),Z522,Z522⟩,⟨(R (R Z1548 u86 86) u96 96),Z5682,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R Z7577 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5267 u87 87) u103 103),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1854 68),(R Z5773 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z6900 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3783,(R (R Z7753 u30 30) u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4340,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5411,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2154,(R Z6066 u31 31),Z2154,Z2154⟩,⟨(R u121 Z2977 121),(R Z7151 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4564 u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1376,(R Z5544 u106 106),Z1376,Z1376⟩,⟨(R Z2370 u14 14),Z6358,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7434 u30 30),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4707,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R (R Z5709 u103 103) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6610,Z2611,Z2611⟩,⟨Z3615,(R Z7650 u30 30),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R Z5291 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1917 117),Z5802,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),(R Z6931 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3858,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4409 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R Z5456 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7201 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4594,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1401 32),Z5571,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6430,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3380,(R (R Z7457 u31 31) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z613 15),(R Z5207 u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1760 u106 106),(R (R Z5729 u103 103) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩,⟨Z3651,(R Z7687 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z916 u86 86),Z5319,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1954,(R Z5825 u124 124),Z1954,Z1954⟩,⟨(R u120 Z2900 120),(R Z6961 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4234 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5365 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2053 u56 56),Z5862,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2927 57),(R Z7015 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4508,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1311 u30 30),Z5488,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2268,Z6226,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7296,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z440,(R Z4662 u124 124),Z440,Z440⟩,⟨Z1475,(R (R Z5669 u106 106) u124 124),Z1475,Z1475⟩,⟨Z2499,(R Z6497 u31 31),Z2499,Z2499⟩,⟨Z3530,(R Z7525 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5248 u87 87) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1825 4),(R Z5759 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z6835 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3739,(R Z7722 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4293,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5388,Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z7123,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u22 Z244 22),(R (R Z4544 u103 103) u124 124),(R u22 Z244 22),(R u22 Z244 22)⟩,⟨Z1339,Z5525,Z1339,Z1339⟩,⟨(R Z2346 u110 110),Z6306,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7391 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4689,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5687,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,(R Z6542 u30 30),Z2576,Z2576⟩,⟨Z3575,(R Z7587 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1862 68),(R Z5782 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z6907 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3799,(R (R Z7758 u30 30) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4360 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1139,Z5422,Z1139,Z1139⟩,⟨Z2161,Z6082,Z2161,Z2161⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z340 4),(R Z4569 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,Z5554,Z1384,Z1384⟩,⟨(R u47 Z2404 47),Z6378,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),(R Z4724 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1703 65),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,⟨Z3620,(R (R Z7656 u31 31) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u22 Z877 22),(R Z5297 u87 87),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1929,(R Z5808 u124 124),Z1929,Z1929⟩,⟨(R u53 Z2818 53),(R Z6936 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3862,(R Z7822 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4420,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),(R Z5463 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2236 u111 111),Z6146,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3041 121),(R Z7239 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4604,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1412 32),(R Z5585 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6450,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3415,(R Z7475 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z633 78),(R Z5215 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1764 u106 106),(R (R Z5735 u103 103) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2689 u56 56),(R (R Z6698 u64 64) u110 110),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3689,(R Z7692 u30 30),Z3689,Z3689⟩⟩,⟨⟨Z942,Z5326,Z942,Z942⟩,⟨(R Z1972 u110 110),Z5830,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2904 120),(R Z6981 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4248 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5371 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u120 Z2068 120),(R Z5872 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2931 121),(R Z7026 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4512,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1326,Z5494,Z1326,Z1326⟩,⟨(R Z2290 u106 106),Z6250,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7306 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4669,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1496,Z5673,Z1496,Z1496⟩,⟨(R (R Z2503 u110 110) u111 111),Z6513,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3538,(R (R Z7535 u31 31) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5256 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1833 4),(R Z5763 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6846 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,(R Z7732 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5394 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2131 u106 106),Z6030,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),(R Z7131 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4551 u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1363 u31 31),(R Z5534 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2351,Z6322,Z2351,Z2351⟩,⟨Z3259,(R Z7401 u30 30),Z3259,Z3259⟩⟩,⟨⟨(R Z545 u79 79),(R Z4697 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5693,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2600,(R (R Z6566 u30 30) u64 64),Z2600,Z2600⟩,⟨Z3589,Z7641,Z3589,Z3589⟩⟩,⟨⟨(R u78 Z799 78),(R Z5280 u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1874 53),Z5789,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6913 u110 110),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3809,(R (R (R Z7765 u30 30) u64 64) u110 110),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4368,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1155 u31 31),Z5430,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u47 Z2194 47),(R Z6098 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3003 57),(R Z7187 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4579 u106 106) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1389,Z5560,Z1389,Z1389⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6398 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3352,(R (R Z7444 u30 30) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z583 68),Z4730,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1718,(R Z5718 u103 103),Z1718,Z1718⟩,⟨Z2659,Z6646,Z2659,Z2659⟩,⟨Z3635,(R Z7663 u110 110),Z3635,Z3635⟩⟩,⟨⟨Z892,(R Z5306 u87 87),Z892,Z892⟩,⟨Z1937,(R Z5815 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z6940,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3873,(R Z7836 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4477,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),(R Z5468 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),(R Z6166 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3072,(R Z7247 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z392 1),Z4624,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1423,(R Z5655 u103 103),Z1423,Z1423⟩,⟨(R u47 Z2456 47),Z6462,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3424,(R (R Z7485 u64 64) u110 110),Z3424,Z3424⟩⟩,⟨⟨Z645,(R Z5220 u87 87),Z645,Z645⟩,⟨Z1788,(R Z5741 u103 103),Z1788,Z1788⟩,⟨(R u120 Z2699 120),Z6717,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3696,(R Z7700 u31 31),Z3696,Z3696⟩⟩,⟨⟨Z958,Z5332,Z958,Z958⟩,⟨(R Z1976 u110 110),Z5837,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2908 120),Z6986,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4194 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5375 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u120 Z2073 120),Z5966,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2936 121),Z7038,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4523 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1330,Z5502,Z1330,Z1330⟩,⟨(R (R Z2294 u106 106) u124 124),Z6266,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7344 u31 31),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4673,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u78 Z1532 78),Z5678,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6518 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3555,(R (R Z7563 u64 64) u110 110),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5261 u87 87) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1838 4),(R Z5768 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6877 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R (R Z7744 u30 30) u110 110),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4324,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1082 22),(R Z5400 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2147,Z6046,Z2147,Z2147⟩,⟨(R u57 Z2953 57),(R Z7137 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z304,(R Z4560 u106 106),Z304,Z304⟩,⟨Z1372,(R Z5540 u103 103),Z1372,Z1372⟩,⟨Z2359,Z6342,Z2359,Z2359⟩,⟨(R u120 Z3292 120),(R Z7414 u31 31),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4702,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z5705 u124 124),Z1659,Z1659⟩,⟨Z2607,(R Z6594 u31 31),Z2607,Z2607⟩,⟨Z3595,(R Z7645 u30 30),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R Z5285 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z5796,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6921,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3835,(R (R Z7775 u31 31) u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4388,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u32 Z1190 32),Z5446,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2207 47),Z6110,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3013 57),Z7194,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4586 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z5566,Z1394,Z1394⟩,⟨(R u47 Z2412 47),(R Z6414 u31 31),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3359,(R (R Z7452 u30 30) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5197 u87 87) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1736,(R Z5723 u103 103),Z1736,Z1736⟩,⟨Z2663,(R Z6658 u110 110),Z2663,Z2663⟩,⟨Z3644,(R Z7674 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R Z911 u86 86),Z5313,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1945,(R Z5820 u124 124),Z1945,Z1945⟩,⟨(R u120 Z2893 120),(R Z6945 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4486,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),Z5474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6190,Z2245,Z2245⟩,⟨Z3076,(R Z7252 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1444 u124 124),(R (R Z5660 u103 103) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u47 Z2463 47),(R Z6477 u110 110),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3491,(R Z7502 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z681 78),(R Z5226 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1799,(R Z5746 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6781,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3713,Z7707,Z3713,Z3713⟩⟩,⟨⟨(R Z968 u87 87),Z5339,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u47 Z1985 47),Z5845,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2914 57),(R Z6993 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4214 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4230 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z5362,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7003 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4501 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,(R Z5485 u124 124),Z1302,Z1302⟩,⟨Z2264,Z6213,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7264 u31 31) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5665 u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2480 u64 64),(R Z6493 u30 30),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3505,Z7514,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z690 78),(R Z5233 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1817 u103 103),(R Z5755 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2726 53),(R Z6830 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7717 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4282,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5381 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2089 57),(R Z5990 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),(R Z7117 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4536 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1336,(R Z5522 u106 106),Z1336,Z1336⟩,⟨(R (R Z2342 u110 110) u111 111),Z6294,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3208 u110 110),(R (R Z7361 u30 30) u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z523,(R Z4684 u124 124),Z523,Z523⟩,⟨Z1592,(R Z5684 u124 124),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6531 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3569,Z7580,Z3569,Z3569⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z5269 u87 87) u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1857 68),(R Z5777 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6901,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3784,(R Z7754 u30 30),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4344,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z5415 u124 124),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨(R u121 Z2979 121),(R Z7159 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z334,(R Z4566 u106 106),Z334,Z334⟩,⟨Z1377,(R (R Z5548 u106 106) u124 124),Z1377,Z1377⟩,⟨(R Z2371 u14 14),(R Z6362 u30 30),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3317,(R Z7435 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z563 4),Z4708,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),(R (R Z5710 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6614 u110 110),Z2613,Z2613⟩,⟨Z3616,(R (R Z7651 u30 30) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z859,(R Z5292 u87 87),Z859,Z859⟩,⟨(R Z1919 u103 103),(R Z5804 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2787 117),Z6932,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3859,(R Z7811 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4410 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1242 57),(R Z5457 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R Z6130 u30 30),Z2225,Z2225⟩,⟨(R u121 Z3038 121),(R Z7228 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4596,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1404,(R Z5574 u124 124),Z1404,Z1404⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6434 u110 110),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3382,(R (R Z7460 u31 31) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z615 15),(R Z5208 u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1761,(R Z5730 u103 103),Z1761,Z1761⟩,⟨Z2675,(R Z6686 u64 64),Z2675,Z2675⟩,⟨Z3674,(R (R Z7688 u30 30) u31 31),Z3674,Z3674⟩⟩,⟨⟨Z917,Z5320,Z917,Z917⟩,⟨Z1962,Z5826,Z1962,Z1962⟩,⟨(R u120 Z2901 120),Z6964,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4242 u87 87) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z5366 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2055 u56 56),(R Z5866 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2928 57),(R Z7018 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z175,Z4509,Z175,Z175⟩,⟨(R Z1313 u30 30),(R Z5491 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2273,Z6234,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7298 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z450,(R Z4664 u124 124),Z450,Z450⟩,⟨Z1476,(R Z5670 u106 106),Z1476,Z1476⟩,⟨Z2500,(R Z6498 u31 31),Z2500,Z2500⟩,⟨Z3531,(R Z7526 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5249 u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1827 4),(R Z5760 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6838 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,(R Z7723 u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4296,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z5389,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u121 Z2125 121),(R Z6014 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z7124 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R Z250 u14 14),(R Z4546 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1340,(R Z5529 u124 124),Z1340,Z1340⟩,⟨(R Z2347 u111 111),(R Z6310 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3244,(R (R Z7394 u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R Z541 u79 79),Z4690,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5690 u124 124),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2581,(R Z6550 u30 30),Z2581,Z2581⟩,⟨Z3577,(R (R Z7596 u30 30) u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5276 u87 87) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1863 68),(R (R Z5786 u106 106) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z6908 u31 31),Z2753,Z2753⟩,⟨Z3801,(R (R Z7759 u30 30) u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4362,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1150 u31 31),Z5424,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2162,(R Z6085 u110 110),Z2162,Z2162⟩,⟨(R u57 Z3000 57),(R Z7179 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4572 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1385,(R Z5556 u124 124),Z1385,Z1385⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6382,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3339,(R Z7440 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z577 68),(R Z4725 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,(R (R Z5715 u103 103) u106 106),Z1706,Z1706⟩,⟨Z2647,Z6634,Z2647,Z2647⟩,⟨Z3629,(R Z7658 u31 31),Z3629,Z3629⟩⟩,⟨⟨Z879,(R (R Z5300 u87 87) u124 124),Z879,Z879⟩,⟨Z1931,Z5809,Z1931,Z1931⟩,⟨(R u53 Z2819 53),(R Z6937 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3864,(R Z7826 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4472 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1254 57),(R Z5465 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u111 111),Z6150,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3060,Z7241,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z379 68),(R Z4609 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1413 32),Z5586,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6454 u30 30),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3417,(R Z7478 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z634 78),(R Z5216 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1765,(R Z5736 u103 103),Z1765,Z1765⟩,⟨(R u120 Z2693 120),(R Z6710 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3690,(R (R Z7693 u30 30) u110 110),Z3690,Z3690⟩⟩,⟨⟨Z945,(R Z5329 u103 103),Z945,Z945⟩,⟨Z1973,Z5831,Z1973,Z1973⟩,⟨(R u120 Z2905 120),(R Z6982 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4250 u87 87),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5372 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u120 Z2070 120),Z5895,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2932 121),(R Z7030 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4514 u103 103) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1327,(R Z5496 u124 124),Z1327,Z1327⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6254 u30 30),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7333 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z464,Z4670,Z464,Z464⟩,⟨Z1497,Z5674,Z1497,Z1497⟩,⟨(R (R Z2504 u110 110) u111 111),Z6514,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3539,(R Z7542 u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z706 15),(R Z5257 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1834 4),(R (R Z5765 u106 106) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R (R (R Z7737 u30 30) u31 31) u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4310,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5395,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2137,Z6034,Z2137,Z2137⟩,⟨(R u57 Z2950 57),(R Z7132 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4552 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1364 u31 31),(R Z5535 u103 103),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2353,Z6326,Z2353,Z2353⟩,⟨(R Z3260 u111 111),Z7403,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z546,(R Z4698 u124 124),Z546,Z546⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5695 u124 124),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2601,(R (R Z6568 u30 30) u64 64),Z2601,Z2601⟩,⟨Z3591,(R Z7642 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5282 u87 87) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u53 Z1879 53),(R Z5793 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z6915,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3823,(R (R Z7768 u30 30) u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4380 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5443 u103 103),Z1182,Z1182⟩,⟨(R u47 Z2195 47),(R Z6100 u64 64),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z3010 57),Z7191,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4580 u106 106) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1390,(R Z5563 u124 124),Z1390,Z1390⟩,⟨(R u47 Z2409 47),Z6402,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3353,(R Z7447 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),Z4731,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1726,(R Z5719 u103 103),Z1726,Z1726⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩,⟨Z3637,(R Z7666 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z894,(R (R Z5310 u87 87) u124 124),Z894,Z894⟩,⟨Z1939,Z5816,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6941,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3874,(R (R Z7839 u64 64) u110 110),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4479,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),(R (R Z5470 u106 106) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),Z6174,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3073 u64 64),(R (R Z7248 u30 30) u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4629,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1441 u96 96),(R Z5656 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2458 47),Z6466,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3427,(R Z7488 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u79 79),(R Z5223 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1789,(R Z5742 u103 103),Z1789,Z1789⟩,⟨(R u120 Z2704 120),Z6719,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3708,(R (R Z7701 u31 31) u110 110),Z3708,Z3708⟩⟩,⟨⟨(R Z964 u87 87),Z5333,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1981,(R Z5840 u124 124),Z1981,Z1981⟩,⟨(R u120 Z2909 120),(R Z6988 u110 110),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5376 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u120 Z2076 120),Z5970,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2937 121),(R Z7078 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4524 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1332,(R Z5506 u124 124),Z1332,Z1332⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨Z3197,Z7348,Z3197,Z3197⟩⟩,⟨⟨Z493,Z4676,Z493,Z493⟩,⟨Z1533,Z5679,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6519 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,Z7567,Z3563,Z3563⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z5262 u87 87) u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u68 Z1848 68),(R Z5769 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6884,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,(R Z7746 u30 30),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4332 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1088 22),Z5401,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2149,Z6054,Z2149,Z2149⟩,⟨(R u57 Z2954 57),(R Z7140 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4561 u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1373,(R Z5541 u103 103),Z1373,Z1373⟩,⟨Z2360,(R Z6346 u64 64),Z2360,Z2360⟩,⟨Z3293,(R Z7422 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z5706 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R Z6598 u31 31) u64 64),Z2608,Z2608⟩,⟨Z3596,(R Z7646 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z5286 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),(R Z5799 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6923 u31 31),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3837,(R Z7780 u31 31),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4394,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5447,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R u57 Z3014 57),Z7197,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4587 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1395 32),Z5567,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2413 47),Z6418,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3373,(R Z7453 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R Z5200 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1738,(R Z5724 u103 103),Z1738,Z1738⟩,⟨Z2665,Z6666,Z2665,Z2665⟩,⟨Z3645,(R Z7677 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R Z913 u86 86),(R Z5316 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1948,Z5821,Z1948,Z1948⟩,⟨(R u120 Z2894 120),Z6948,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4488,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z6194 u30 30),Z2248,Z2248⟩,⟨(R Z3077 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5661 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2465,(R Z6478 u110 110),Z2465,Z2465⟩,⟨Z3493,(R Z7503 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z683 78),(R Z5227 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1813 u103 103),(R (R Z5750 u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2722 53),(R Z6784 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,(R Z7708 u110 110),Z3725,Z3725⟩⟩,⟨⟨(R Z969 u87 87),(R Z5353 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u47 Z1986 47),Z5846,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2916 57),(R Z6995 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4216 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4232 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z5363 u103 103) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2032,(R Z5860 u124 124),Z2032,Z2032⟩,⟨(R u57 Z2922 57),(R (R Z7005 u31 31) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4504 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1309 u30 30),Z5486,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2266,Z6214,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4653,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5666 u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2497,(R Z6494 u30 30),Z2497,Z2497⟩,⟨Z3527,(R Z7521 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z692 78),(R Z5234 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1818,(R Z5756 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6831,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4286,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z5383,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z7119 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z225,(R (R Z4541 u103 103) u124 124),Z225,Z225⟩,⟨Z1337,Z5523,Z1337,Z1337⟩,⟨(R (R Z2344 u110 110) u111 111),Z6298,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3209 u110 110),(R (R Z7366 u31 31) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z529,Z4686,Z529,Z529⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5685,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6534 u30 30) u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3570,Z7583,Z3570,Z3570⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5270 u87 87) u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1859 68),(R Z5778 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z6902,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3789,(R (R Z7755 u30 30) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,Z4346,Z88,Z88⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5416 u124 124),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨(R u121 Z2981 121),(R Z7166 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4567 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1379,(R Z5550 u106 106),Z1379,Z1379⟩,⟨(R u47 Z2402 47),Z6370,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3323,Z7436,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z564 4),(R Z4721 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R (R Z5711 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6622,Z2623,Z2623⟩,⟨Z3617,(R Z7652 u31 31),Z3617,Z3617⟩⟩,⟨⟨Z864,(R (R Z5295 u87 87) u124 124),Z864,Z864⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨Z2806,Z6934,Z2806,Z2806⟩,⟨Z3860,(R (R Z7814 u64 64) u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4414,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1245 57),(R (R Z5461 u103 103) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z7237 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4599,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1407 32),Z5576,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2418 47),Z6442,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5211 u87 87) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1762 u106 106),(R Z5731 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6694 u110 110),Z2680,Z2680⟩,⟨Z3675,(R Z7689 u30 30),Z3675,Z3675⟩⟩,⟨⟨Z935,(R Z5324 u124 124),Z935,Z935⟩,⟨Z1963,Z5827,Z1963,Z1963⟩,⟨(R u120 Z2902 120),(R Z6970 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4244 u87 87) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5368 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2056 u56 56),(R Z5867 u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2929 57),(R Z7021 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4510,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,Z5492,Z1316,Z1316⟩,⟨Z2275,Z6238,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7302,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z456,Z4666,Z456,Z456⟩,⟨Z1487,(R Z5671 u106 106),Z1487,Z1487⟩,⟨(R (R Z2501 u110 110) u111 111),Z6502,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3534,(R (R Z7527 u30 30) u110 110),Z3534,Z3534⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5251 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1828 4),(R Z5761 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R (R Z6839 u30 30) u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3743,(R Z7726 u64 64),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4302 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z5390,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7127 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4548 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1341,Z5531,Z1341,Z1341⟩,⟨Z2349,(R Z6314 u31 31),Z2349,Z2349⟩,⟨Z3246,(R Z7397 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z543,Z4691,Z543,Z543⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5691,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2582,(R (R Z6554 u30 30) u110 110),Z2582,Z2582⟩,⟨Z3579,(R Z7633 u30 30),Z3579,Z3579⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5278 u87 87),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1864 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6909,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3803,(R (R Z7762 u30 30) u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4364,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),(R Z5428 u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2189,(R Z6086 u110 110),Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7183,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4577 u106 106) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1386,Z5558,Z1386,Z1386⟩,⟨(R u47 Z2406 47),(R Z6386 u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3341,Z7442,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R Z4726 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R (R Z5716 u103 103) u106 106),Z1712,Z1712⟩,⟨Z2648,(R Z6637 u110 110),Z2648,Z2648⟩,⟨Z3632,(R (R Z7659 u31 31) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u22 Z882 22),(R Z5302 u87 87),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1933,Z5810,Z1933,Z1933⟩,⟨(R u53 Z2820 53),Z6938,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3866,(R (R Z7829 u64 64) u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4474 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1256,(R Z5466 u106 106),Z1256,Z1256⟩,⟨(R Z2238 u111 111),(R Z6154 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3061,Z7243,Z3061,Z3061⟩⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨Z1418,(R (R Z5653 u103 103) u106 106),Z1418,Z1418⟩,⟨Z2454,(R Z6456 u30 30),Z2454,Z2454⟩,⟨Z3420,(R Z7479 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z635 78),(R Z5217 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1782,(R Z5737 u103 103),Z1782,Z1782⟩,⟨Z2696,Z6714,Z2696,Z2696⟩,⟨Z3691,(R (R Z7696 u30 30) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z947,(R Z5330 u106 106),Z947,Z947⟩,⟨(R Z1974 u110 110),(R Z5835 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2906 120),(R Z6983 u31 31),(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5373 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2071,Z5954,Z2071,Z2071⟩,⟨(R u121 Z2933 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4516 u103 103) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1328,Z5498,Z1328,Z1328⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6258 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7342 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4671,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1498,Z5675,Z1498,Z1498⟩,⟨(R Z2506 u110 110),Z6515,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3540,Z7544,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1836 4),(R Z5766 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6858,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4312,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5396,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2140,Z6038,Z2140,Z2140⟩,⟨(R u57 Z2951 57),(R (R Z7133 u30 30) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4554 u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1368,(R Z5537 u103 103),Z1368,Z1368⟩,⟨Z2354,Z6330,Z2354,Z2354⟩,⟨(R Z3261 u111 111),(R Z7407 u110 110),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4700 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5697,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2602,(R Z6570 u31 31),Z2602,Z2602⟩,⟨Z3593,(R (R Z7643 u30 30) u31 31),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z5283 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),Z5794,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6916 u64 64),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3830,(R Z7771 u31 31),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5444 u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u47 Z2196 47),Z6102,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3011 57),(R Z7192 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4582 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1391,Z5564,Z1391,Z1391⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6406,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3355,(R Z7448 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),Z4732,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1729,(R Z5720 u103 103),Z1729,Z1729⟩,⟨Z2661,Z6654,Z2661,Z2661⟩,⟨Z3641,Z7671,Z3641,Z3641⟩⟩,⟨⟨Z899,(R (R Z5311 u87 87) u124 124),Z899,Z899⟩,⟨Z1942,Z5817,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6942 u110 110),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3875,(R (R Z7845 u64 64) u110 110),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4480,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),(R Z5472 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R Z3074 u64 64),(R Z7249 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4632,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5657 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u47 Z2459 47),Z6470,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5224 u87 87) u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1790,(R (R Z5744 u103 103) u124 124),Z1790,Z1790⟩,⟨(R u120 Z2705 120),Z6749,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3710,(R (R Z7704 u31 31) u64 64),Z3710,Z3710⟩⟩,⟨⟨(R Z966 u87 87),(R Z5337 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u47 Z1982 47),Z5841,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2910 120),(R Z6991 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R (R Z4210 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4270 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z5377 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2078 u103 103),Z5974,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2938 121),Z7084,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4526 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1333,(R Z5507 u124 124),Z1333,Z1333⟩,⟨(R u47 Z2299 47),Z6274,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3205 u110 110),(R Z7349 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4681 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u78 Z1536 78),Z5680,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3564,(R Z7568 u30 30),Z3564,Z3564⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u68 Z1851 68),(R (R Z5771 u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6886,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R (R Z7747 u30 30) u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4334,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5402,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2151,Z6058,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R (R Z7141 u31 31) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4562 u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1374,(R Z5542 u106 106),Z1374,Z1374⟩,⟨Z2362,Z6350,Z2362,Z2362⟩,⟨(R u120 Z3298 120),(R Z7424 u30 30),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4705,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1680,Z5707,Z1680,Z1680⟩,⟨Z2609,Z6602,Z2609,Z2609⟩,⟨Z3613,(R Z7647 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5289 u87 87) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),Z5800,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6927,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3841,(R (R Z7787 u31 31) u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4396,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5453,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2219,Z6118,Z2219,Z2219⟩,⟨(R u57 Z3015 57),(R Z7198 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4588 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1396,(R Z5569 u124 124),Z1396,Z1396⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6422,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3375,(R Z7455 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z5201 u87 87),Z599,Z599⟩,⟨Z1744,(R Z5725 u103 103),Z1744,Z1744⟩,⟨Z2666,(R Z6670 u64 64),Z2666,Z2666⟩,⟨Z3647,(R Z7681 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z914,(R Z5317 u106 106),Z914,Z914⟩,⟨Z1949,Z5822,Z1949,Z1949⟩,⟨(R u120 Z2895 120),(R Z6955 u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4490,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R Z5478 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6202,Z2254,Z2254⟩,⟨(R Z3078 u64 64),(R Z7257 u31 31),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4647,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5662 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2467,Z6486,Z2467,Z2467⟩,⟨Z3495,(R Z7508 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z684 78),(R Z5228 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1814 u103 103),(R (R Z5751 u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2723 53),(R Z6819 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3726,(R Z7711 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z970,Z5354,Z970,Z970⟩,⟨Z1987,(R Z5850 u124 124),Z1987,Z1987⟩,⟨(R u57 Z2917 57),(R (R Z6997 u30 30) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4224 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4233 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5364 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2052,(R Z5861 u124 124),Z2052,Z2052⟩,⟨(R u57 Z2926 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4506,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1310 u30 30),Z5487,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2267,(R Z6218 u110 110),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7289 u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z436,Z4656,Z436,Z436⟩,⟨(R Z1472 u30 30),(R Z5667 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,(R Z6495 u30 30),Z2498,Z2498⟩,⟨Z3528,(R (R Z7522 u30 30) u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5247 u87 87) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1822 4),(R (R Z5758 u106 106) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6833,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3738,(R Z7719 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4290,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z5387 u124 124),Z1018,Z1018⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),Z7120,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z228,(R (R Z4542 u103 103) u124 124),Z228,Z228⟩,⟨Z1338,Z5524,Z1338,Z1338⟩,⟨(R (R Z2345 u110 110) u111 111),Z6302,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3211,(R (R Z7369 u31 31) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z535,Z4688,Z535,Z535⟩,⟨(R (R Z1601 u87 87) u96 96),Z5686,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2560,(R Z6538 u30 30),Z2560,Z2560⟩,⟨Z3574,Z7586,Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z5271 u87 87) u106 106),Z758,Z758⟩,⟨(R u68 Z1860 68),(R Z5781 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6906,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3792,(R Z7757 u30 30),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4358 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z5417,Z1135,Z1135⟩,⟨Z2160,Z6078,Z2160,Z2160⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7169 u64 64) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4568 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1381,Z5552,Z1381,Z1381⟩,⟨(R u47 Z2403 47),Z6374,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3331,Z7438,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z566 4),(R Z4722 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R (R Z5712 u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z6626 u64 64),Z2634,Z2634⟩,⟨Z3619,(R Z7655 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z871 22),(R Z5296 u87 87),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1928,Z5806,Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z6935,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3861,(R Z7819 u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4418,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1248 57),(R Z5462 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨(R u121 Z3040 121),(R Z7238 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4600,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6446 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3413,Z7474,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z632 78),(R Z5213 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1763 u106 106),(R Z5732 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R (R Z6697 u64 64) u110 110),Z2681,Z2681⟩,⟨Z3677,(R Z7691 u30 30),Z3677,Z3677⟩⟩,⟨⟨Z941,Z5325,Z941,Z941⟩,⟨(R Z1971 u110 110),(R Z5829 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2903 120),(R Z6972 u30 30),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4246 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R Z5370 u103 103) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2067,Z5868,Z2067,Z2067⟩,⟨(R u121 Z2930 121),(R Z7023 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4511,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1325,Z5493,Z1325,Z1325⟩,⟨(R (R Z2289 u106 106) u124 124),Z6246,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3158,(R Z7303 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R Z461 u14 14),Z4668,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1495,Z5672,Z1495,Z1495⟩,⟨(R (R Z2502 u110 110) u111 111),Z6510,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3536,(R (R Z7530 u30 30) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5255 u87 87) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1831 4),(R Z5762 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z6843 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3749,(R (R Z7729 u64 64) u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4303 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5391,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u121 Z2128 121),(R Z6026 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7129 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4550 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1349,(R (R Z5532 u103 103) u106 106),Z1349,Z1349⟩,⟨Z2350,Z6318,Z2350,Z2350⟩,⟨(R Z3258 u111 111),Z7400,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z544 u79 79),Z4692,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1623 32),Z5692,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,(R Z6562 u30 30),Z2585,Z2585⟩,⟨Z3585,(R Z7639 u110 110),Z3585,Z3585⟩⟩,⟨⟨(R u78 Z797 78),(R Z5279 u87 87),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1871,(R Z5788 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6912,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3806,(R (R Z7764 u30 30) u110 110),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4366,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),Z5429,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨(R u57 Z3002 57),(R Z7184 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4578 u106 106) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1387,Z5559,Z1387,Z1387⟩,⟨(R u47 Z2407 47),Z6394,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3351,(R Z7443 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z581 68),(R Z4728 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1717,(R Z5717 u103 103),Z1717,Z1717⟩,⟨Z2649,(R Z6638 u110 110),Z2649,Z2649⟩,⟨Z3633,Z7661,Z3633,Z3633⟩⟩,⟨⟨Z888,(R (R Z5304 u87 87) u124 124),Z888,Z888⟩,⟨Z1935,(R Z5814 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z6939,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3868,(R Z7833 u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4476 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),(R Z5467 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨Z3062,(R Z7244 u110 110),Z3062,Z3062⟩⟩,⟨⟨(R u1 Z389 1),Z4622,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1422,(R Z5654 u103 103),Z1422,Z1422⟩,⟨(R u47 Z2455 47),(R Z6458 u31 31),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3422,(R Z7482 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z644,(R (R Z5219 u87 87) u124 124),Z644,Z644⟩,⟨Z1787,(R (R Z5740 u103 103) u124 124),Z1787,Z1787⟩,⟨(R u120 Z2698 120),Z6716,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3692,(R Z7699 u31 31),Z3692,Z3692⟩⟩,⟨⟨Z952,Z5331,Z952,Z952⟩,⟨(R Z1975 u110 110),(R Z5836 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2907 120),Z6985,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5374 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u120 Z2072 120),Z5962,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2934 121),(R Z7036 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4520 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1329,(R Z5500 u124 124),Z1329,Z1329⟩,⟨(R Z2293 u124 124),Z6262,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3183 u30 30),(R Z7343 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z478 78),Z4672,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1499,(R Z5677 u124 124),Z1499,Z1499⟩,⟨Z2507,(R Z6517 u110 110),Z2507,Z2507⟩,⟨Z3543,(R Z7560 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5260 u87 87) u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1837 4),(R Z5767 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z6861,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7743 u30 30),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4314,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5397,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨(R u57 Z2952 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4556 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1370,(R (R Z5539 u103 103) u124 124),Z1370,Z1370⟩,⟨Z2356,(R Z6334 u110 110),Z2356,Z2356⟩,⟨(R Z3263 u111 111),Z7412,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z551 4),Z4701,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5701,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2606,(R Z6581 u31 31),Z2606,Z2606⟩,⟨Z3594,(R Z7644 u30 30),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R Z5284 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1891 53),Z5795,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6917,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3833,(R (R Z7772 u31 31) u110 110),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4384 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1187 32),Z5445,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7193 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4584 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1393,Z5565,Z1393,Z1393⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6410 u30 30),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3357,(R (R Z7449 u30 30) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z589 68),(R Z5194 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1734,(R (R Z5722 u103 103) u124 124),Z1734,Z1734⟩,⟨Z2662,(R Z6657 u110 110),Z2662,Z2662⟩,⟨Z3642,(R Z7672 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z905,(R Z5312 u87 87),Z905,Z905⟩,⟨Z1944,Z5818,Z1944,Z1944⟩,⟨(R u117 Z2843 117),Z6944,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4484,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),Z5473,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨(R Z3075 u64 64),(R Z7250 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4637 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5658 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u47 Z2461 47),Z6474,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3489,Z7501,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5225 u87 87) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1793,(R Z5745 u103 103),Z1793,Z1793⟩,⟨(R Z2716 u124 124),Z6779,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3712,Z7706,Z3712,Z3712⟩⟩,⟨⟨Z967,Z5338,Z967,Z967⟩,⟨Z1984,Z5842,Z1984,Z1984⟩,⟨(R u120 Z2911 120),(R (R Z6992 u30 30) u31 31),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4211 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4274 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z5379 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z7108 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4528 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1334,Z5508,Z1334,Z1334⟩,⟨Z2320,(R Z6278 u110 110),Z2320,Z2320⟩,⟨Z3206,(R Z7352 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z517,(R Z4682 u124 124),Z517,Z517⟩,⟨(R u78 Z1545 78),Z5681,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6529 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,Z7576,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5266 u87 87) u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),(R Z5772 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z6897 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3782,(R Z7749 u30 30),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4336,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5407,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2153,(R Z6062 u30 30),Z2153,Z2153⟩,⟨(R u57 Z2956 57),(R (R Z7144 u31 31) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4563 u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1375,(R Z5543 u106 106),Z1375,Z1375⟩,⟨Z2365,Z6354,Z2365,Z2365⟩,⟨(R u120 Z3304 120),(R Z7433 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4706,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6606,Z2610,Z2610⟩,⟨Z3614,(R (R Z7648 u30 30) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),(R Z5290 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z5801,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z6928 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3854,(R (R Z7790 u31 31) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4398,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,(R Z5455 u103 103),Z1235,Z1235⟩,⟨Z2223,Z6122,Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z7200,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4592,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,Z5570,Z1398,Z1398⟩,⟨(R u47 Z2415 47),Z6426,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3376,(R Z7456 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z5205 u87 87) u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1750,(R Z5726 u103 103),Z1750,Z1750⟩,⟨Z2668,(R Z6674 u110 110),Z2668,Z2668⟩,⟨Z3649,(R (R Z7684 u64 64) u110 110),Z3649,Z3649⟩⟩,⟨⟨(R Z915 u86 86),Z5318,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨(R u120 Z2899 120),(R Z6958 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4493,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z6206,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7259 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5663 u106 106),Z1447,Z1447⟩,⟨Z2469,(R Z6490 u64 64),Z2469,Z2469⟩,⟨Z3498,(R Z7511 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z686 78),(R Z5229 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1815,(R Z5752 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z6820 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,Z7712,Z3729,Z3729⟩⟩,⟨⟨(R u4 Z973 4),Z5355,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1992 47),(R Z5851 u124 124),(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u57 Z2918 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4226 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31640 ok31640)
