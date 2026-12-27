import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 7969714092754625363980) (lf 155653)) (node (lf 1035927981128999046) (lf 1008919575289135182) (lf 7305766421785276301338) (lf 1035927981128999046)) (node (lf 52232238784583) (lf 1135043453861691438) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 1117010363385856086) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 9060073516) (lf 7305604285601620901902) (lf 7379454317793767374980)) (node (lf 12282405043) (lf 138546787336197) (lf 120957285564452) (lf 12282405043)) (node (lf 119311441649815) (lf 7527109351664846848054) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 1044959917515800588) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 125353386082350) (lf 6789122476433113088020) (lf 1220629)) (node (lf 136901614280857) (lf 1008906378532012076) (lf 999920076843630662) (lf 136901614280857)) (node (lf 778319) (lf 102260621869114) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1022424877887946778) (lf 974959) (lf 974959))) (node (node (lf 4228128795) (lf 1116992772206690358) (lf 6493974572352735019030) (lf 4228128795)) (node (lf 1026932878649892996) (lf 1135043453861691436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 9150611993433217990732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 124807723745348) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3260777) (lf 8560081960708442816524) (lf 1204363)) (node (lf 11879653541) (lf 123151745449989) (lf 8560289133987883630618) (lf 11879653541)) (node (lf 999912930287337614) (lf 8486340042399976734772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927759) (lf 1117015860944044122) (lf 7449927759) (lf 7449927759))) (node (node (lf 3020005387) (lf 113254932512775) (lf 6125057700878335901710) (lf 3020005387)) (node (lf 11363716797751741415444) (lf 1080989263820882020) (lf 8191183127821809025072) (lf 11363716797751741415444)) (node (lf 53332287348821) (lf 927841584434233398) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 138003474399246) (lf 16712114357) (lf 16712114357))) (node (node (lf 819738705199775878) (lf 918833285130780677) (lf 7010510426915794632724) (lf 819738705199775878)) (node (lf 1532085) (lf 112155823800364) (lf 1532085) (lf 1532085)) (node (lf 6510288929) (lf 1035930175722438714) (lf 6510288929) (lf 6510288929)) (node (lf 3293443) (lf 1130507970812559392) (lf 3293443) (lf 3293443))) (node (node (lf 6375858199) (lf 102263507599418) (lf 8191102048734865047574) (lf 6375858199)) (node (lf 1646665) (lf 1135007169977434158) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 8486466157483194499150) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227961) (lf 1022439175700070488) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3506547) (lf 1044912086343876620) (lf 122887)) (node (lf 24741897609229) (lf 138547391594580) (lf 8560118000500578123808) (lf 24741897609229)) (node (lf 5704933443) (lf 8412643138097551884340) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074417) (lf 8855473106447699329120) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113259362508934) (lf 125353386082348) (lf 8560145012202737745934) (lf 113259362508934)) (node (lf 93696104730988573316399126) (lf 1135043453861691397) (lf 8560145035292481929272) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 1008906378532306998) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 1022425976996937748) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 1035926879268028468) (lf 7969849205141493235732) (lf 10268893333)) (node (lf 12819325111) (lf 123151745450028) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 9150666026733141884986) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 1044959919126413348) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 1135009369000722437) (lf 8191246163922941165590) (lf 11208532131)) (node (lf 15638143177) (lf 1008918473160097838) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 9150666037728258162766) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 5903624713299868942348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 6051207674188580175886) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 1135024762768031830) (lf 999887084515360800) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 1026919677798596660) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 1022399588180606988) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 100064484048942) (lf 7010438369321756573716) (lf 10805715085)) (node (lf 31339772813353) (lf 918833285130780716) (lf 999903577189777470) (lf 31339772813353)) (node (lf 53332690034775) (lf 7896125300132025040954) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641238745) (lf 1022424877619511318) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102264984453258) (lf 100061195714565) (lf 1044956069761974292) (lf 102264984453258)) (node (lf 14161584323) (lf 136347495645228) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 8265105227498765598796) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260709) (lf 1022421581366280248) (lf 3260709) (lf 3260709))) (node (node (lf 810740302977712260) (lf 1035940073407561804) (lf 6789140494130157486106) (lf 810740302977712260)) (node (lf 12248998395249496195084) (lf 117653784674350) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 1026943867054456916) (lf 1958115) (lf 1958115)) (node (lf 3539285) (lf 8191029985643268849676) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 6493992581253686394892) (lf 286739)) (node (lf 3825541159) (lf 1080977169327194190) (lf 8191210137324945391642) (lf 3825541159)) (node (lf 52232104501263) (lf 819754094268170292) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 8855446079352376918102) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033271307) (lf 98965106622508) (lf 8191048001141289992206) (lf 5033271307)) (node (lf 12282388643) (lf 1026943867054456837) (lf 7010555472807673069606) (lf 12282388643)) (node (lf 118211661586583) (lf 837769592289312822) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 1022401787338113038) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704687637) (lf 131948911902727) (lf 990879888884105236) (lf 5704687637)) (node (lf 1531963) (lf 1116992771199516716) (lf 127558113624144) (lf 1531963)) (node (lf 15034212558) (lf 1080966172667183162) (lf 15034212558) (lf 15034212558)) (node (lf 1024121) (lf 1022435873004388378) (lf 1024121) (lf 1024121))) (node (node (lf 6375612439) (lf 918836583665713157) (lf 7305631311597431685142) (lf 6375612439)) (node (lf 98531217821732469624815622) (lf 98962086723630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 9298239989218691383372) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 1044959921273897028) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3391851) (lf 7231979437793722482700) (lf 1597587)) (node (lf 15637815465) (lf 125351037140997) (lf 8191093047033168429088) (lf 15637815465)) (node (lf 53331750412365) (lf 7600977391653600460852) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 1117018059967332442) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 5637505031) (lf 7305649321597894688782) (lf 81000834017446539126980612)) (node (lf 12416622757) (lf 1135032458745249797) (lf 990899681972748336) (lf 12416622757)) (node (lf 103971162662587912732344344) (lf 8855364996966898057270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748852) (lf 1022399588717477908) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963870385950048390) (lf 98961684070405) (lf 7010555462912068419604) (lf 963870385950048390)) (node (lf 16912957620) (lf 1026932871938015276) (lf 16912957620) (lf 16912957620)) (node (lf 123710025179297) (lf 8412724206189379584058) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 1022435873407041568) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844508686) (lf 1026922976333217797) (lf 7010591492808599076886) (lf 10551960982613844508686)) (node (lf 7047028807) (lf 963872580610506798) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 1008919572671840334) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 127558584336488) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3449251) (lf 1044956069225103372) (lf 1171591)) (node (lf 11068532859376786292772) (lf 1026938369496236037) (lf 7969849211738563002400) (lf 11068532859376786292772)) (node (lf 14430134419) (lf 98962086985780) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 9298240000213807661152) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731791) (lf 126452897726508) (lf 990900779202691086) (lf 2214731791)) (node (lf 105015642841255) (lf 100059182383148) (lf 120958627741752) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1135007169977729078) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16577650871) (lf 124809334915092) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780629) (lf 1116991672560844852) (lf 7305793440084505690132) (lf 10805780629)) (node (lf 1564833) (lf 136347495596076) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280644) (lf 8265069198701746569292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 1022425978204897318) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 927853682484691020) (lf 999920073622405142) (lf 12013854883)) (node (lf 6107553867) (lf 113255335444526) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 1008923970718318676) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 7010429357724455305228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3539327) (lf 7231799294908138962958) (lf 1384583)) (node (lf 11215841098488869093392) (lf 125351037190149) (lf 1044956070567280672) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1135006070466101300) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 1022408384273760268) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 102263641554990) (lf 5903651739295679725588) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 98962086723628) (lf 999920076306759742) (lf 11511025036863824265240)) (node (lf 6510338135) (lf 8486421110491804434490) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933496) (lf 124809334931478) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102264984453258) (lf 100064484343862) (lf 6493947550754970746902) (lf 102264984453258)) (node (lf 55531042021443) (lf 1080987063388209196) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 9150548943038434689100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 138001057972280) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682362613892) (lf 1117004865827602437) (lf 7010510430214329516058) (lf 1026919682362613892)) (node (lf 121509793849541) (lf 126450683035694) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 1135030259721961556) (lf 1859787) (lf 1859787)) (node (lf 3473751) (lf 6789095450437302304780) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7010510422517748121612) (lf 1138821)) (node (lf 7046766629) (lf 1135020364117164037) (lf 8191246166121964421146) (lf 7046766629)) (node (lf 122609439695047) (lf 9297978767246163886132) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 9298185951520720978006) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 102263507337260) (lf 7010483402019495477262) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 1035951068658057312) (lf 7231979452087373643814) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 8855274924974350483510) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 1022408384407977998) (lf 8389566565) (lf 8389566565))) (node (node (lf 98966046916740) (lf 138546786975749) (lf 6789140490831622602772) (lf 98966046916740)) (node (lf 1414162721943142426) (lf 963872580610506796) (lf 1044957174105440350) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 8265105217603160948794) (lf 53332690018385) (lf 53332690018385)) (node (lf 991329) (lf 1022439171539320858) (lf 991329) (lf 991329))) (node (node (lf 1812127759) (lf 927843786745823290) (lf 8191075027137100775446) (lf 1812127759)) (node (lf 127007486173379) (lf 1135006070465789998) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 1026933971449708622) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 1022439174492110918) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3539307) (lf 990896381021896716) (lf 106501)) (node (lf 3959791659) (lf 126452897726548) (lf 7010555469509138186272) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 8265060178308352278580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1135033558256894042) (lf 1974385) (lf 1974385))) (node (node (lf 112159649513604) (lf 6040158213) (lf 990888684574605326) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 1117019160351539302) (lf 990910677089189936) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 1008906378532257846) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 1022408384810631188) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 98962086723591) (lf 8191147083631627206676) (lf 3825410071)) (node (lf 4228341815) (lf 113255335444524) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764448) (lf 9298167921729048674362) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 1130525562998865952) (lf 3227913) (lf 3227913))) (node (node (lf 270353) (lf 1035930177937129530) (lf 855766397941694486) (lf 270353)) (node (lf 5973352521) (lf 1035930175722176558) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803273) (lf 1117005965339344974) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 6051171644292049518604) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3391869) (lf 5903624714399380570126) (lf 598023)) (node (lf 11068532859376786243596) (lf 1080981565829988357) (lf 7305793446681575456800) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 1080962874132299828) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 9298276031209849946212) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 136348368306220) (lf 8191327224318187470862) (lf 3288473613)) (node (lf 135802505322647) (lf 6040174636) (lf 999920075904106552) (lf 135802505322647)) (node (lf 139103322218701) (lf 8855464076158700388406) (lf 139103322218701) (lf 139103322218701)) (node (lf 66528440164409) (lf 1130488178931875862) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563942553) (lf 837769590141796357) (lf 990900779605344276) (lf 14563942553)) (node (lf 1515697) (lf 1026938369496236076) (lf 1515697) (lf 1515697)) (node (lf 130307766132933) (lf 112156226519116) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522845) (lf 1044959919260631078) (lf 3522845) (lf 3522845))) (node (node (lf 29140078338083) (lf 963882479503720524) (lf 7010483408616565243930) (lf 29140078338083)) (node (lf 13758980235) (lf 1117005965339246638) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1117010363385823316) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 990873291277369356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384581) (lf 100064484048903) (lf 8191029986742780477454) (lf 1384581)) (node (lf 16174686353) (lf 126452897726554) (lf 990888686051000356) (lf 16174686353)) (node (lf 103367511432038389123694614) (lf 9298167918430513791028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 1022421578413490188) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 113258757996590) (lf 7010456383720266088468) (lf 12013707411)) (node (lf 12416639157) (lf 1080962874132037676) (lf 990900782826569796) (lf 12416639157)) (node (lf 52232909938767) (lf 927843783457488954) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121530463204868280) (lf 1022405086678351898) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812111373) (lf 1026920779524898870) (lf 7305604289999667413014) (lf 1812111373)) (node (lf 55531042086981) (lf 1080989262411497516) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1080976068271882316) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506477) (lf 1044959920468590648) (lf 3506477) (lf 3506477))) (node (node (lf 56628540203047) (lf 1135019265209892940) (lf 792718202181648410) (lf 56628540203047)) (node (lf 130305886822541) (lf 1026943867054456878) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 1135032458745249876) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 990876589812301836) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 7231916387398939181068) (lf 1138823)) (node (lf 11342766245) (lf 6040485893) (lf 990910675612794906) (lf 11342766245)) (node (lf 122609439662223) (lf 7896044232040197341236) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 9298276023513268551766) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 112155286667271) (lf 7969714093854136991758) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 1135030260326170720) (lf 120957419782182) (lf 11363716797751741530148)) (node (lf 9076770979996205891734) (lf 7896125297933001785398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 1022424877082640398) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546404981246148614) (lf 837768490630152197) (lf 990882087907393556) (lf 84023517546404981246148614)) (node (lf 12819325083) (lf 1035930175722176556) (lf 12819325083) (lf 12819325083)) (node (lf 53332689952801) (lf 9150548933142830039098) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389533793) (lf 1022407286104293408) (lf 8389533793) (lf 8389533793))) (node (node (lf 6375563279) (lf 102263641767994) (lf 7010501420816051503126) (lf 6375563279)) (node (lf 8486430125394151096454) (lf 1008906378532012078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 1135020364117213262) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 124809468690512) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3359091) (lf 990900779068473356) (lf 1155205)) (node (lf 3959775243) (lf 136348368306260) (lf 8560081971703559094304) (lf 3959775243)) (node (lf 101553901350691461164236816) (lf 9298077846437966217268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161841) (lf 8486529217773582450784) (lf 7584161841) (lf 7584161841))) (node (node (lf 81605370723237347941498886) (lf 123154228576300) (lf 855761999895183374) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 1135033558995271782) (lf 855785089639366712) (lf 31339772698647)) (node (lf 136904298930377) (lf 1135007169977679926) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798679) (lf 855765299705135124) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1008905281637974068) (lf 8191183112428646236180) (lf 5972893717)) (node (lf 4228309039) (lf 1117005965339246636) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 9298185936127558189114) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1022421580024102948) (lf 3195149) (lf 3195149))) (node (node (lf 123156108083344) (lf 1080966174210916410) (lf 8560145016600784257046) (lf 123156108083344)) (node (lf 14564270279) (lf 927853678659469358) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 8855464089352839921742) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 639588118269378572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598021) (lf 3506557) (lf 990873291411587086) (lf 598021)) (node (lf 34637770711055) (lf 1117010363385823237) (lf 891800692518862880) (lf 34637770711055)) (node (lf 102762974708232082422267924) (lf 8265105214304626065460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 9298276037806919712880) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 138547525812268) (lf 5903633724897170210836) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 136347495284780) (lf 990900782423916606) (lf 9076626847213796245654)) (node (lf 138553499295948) (lf 9150666024534118629430) (lf 138553499295948) (lf 138553499295948)) (node (lf 66527500640313) (lf 1022408384944848918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 483355) (lf 918834388602028086) (lf 1044916484390387732) (lf 483355)) (node (lf 104465954111648) (lf 123151745499180) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229124) (lf 1080976068271833164) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522851) (lf 124809335144496) (lf 3522851) (lf 3522851))) (node (node (lf 88253503491431971867082756) (lf 1008918473160097797) (lf 7969714100451206758426) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 125351037141038) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941731) (lf 126450683035732) (lf 1941731) (lf 1941731)) (node (lf 3391829) (lf 6051207673089068548108) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646737) (lf 136348502523909) (lf 6125012664882062114830) (lf 1646737)) (node (lf 3959857203) (lf 136347495645189) (lf 8191183121224739258404) (lf 3959857203)) (node (lf 122610110881991) (lf 8855473082258443518004) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 1022435872064864268) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 8926216238) (lf 8191048004439824875540) (lf 14161207443)) (node (lf 16711622839) (lf 918834384642424876) (lf 1044956072983199812) (lf 16711622839)) (node (lf 6376087631) (lf 8855364999165921312826) (lf 6376087631) (lf 6376087631)) (node (lf 208915598835820) (lf 1022413882771505178) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 156132396138508) (lf 1080963973643681797) (lf 8191048005539336503318) (lf 156132396138508)) (node (lf 918844288368394372) (lf 1117019159478976556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 8855446073854818779212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 138003474792510) (lf 3440943) (lf 3440943))) (node (node (lf 127005875298467) (lf 963883575726948357) (lf 7010591495007622332442) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1080990361923141678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 1135039055815114836) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 6789122472035066576908) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 990879888347234316) (lf 548869)) (node (lf 1384489) (lf 1026933973664432206) (lf 855768596964950042) (lf 1384489)) (node (lf 44535523106831) (lf 6863008549512073887796) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 1135024762163773526) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 98959536521221) (lf 693632413309550606) (lf 1138699)) (node (lf 12550840499) (lf 138547391594586) (lf 990910676283883556) (lf 12550840499)) (node (lf 135804250415255) (lf 7600896327959819272246) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 1022398488803180558) (lf 1728691) (lf 1728691))) (node (node (lf 3556974613) (lf 126452763508782) (lf 7010483405318030360596) (lf 3556974613)) (node (lf 16711622825) (lf 1026920777309929516) (lf 120960775290960) (lf 16711622825)) (node (lf 123710025162959) (lf 1008908577555513402) (lf 123710025162959) (lf 123710025162959)) (node (lf 974911) (lf 1022425977399590938) (lf 974911) (lf 974911))) (node (node (lf 6375612443) (lf 1135007169977434117) (lf 6789122477532624715798) (lf 6375612443)) (node (lf 1630279) (lf 819754091852234798) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 9150621000632472748108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 1022435875822960708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7010591487311040937996) (lf 1335435)) (node (lf 12416524453) (lf 123154228576340) (lf 6125057710773940551712) (lf 12416524453)) (node (lf 1071970524325265550) (lf 8855274923874838855732) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 1135030259721961562) (lf 7449927727) (lf 7449927727))) (node (node (lf 3020038157) (lf 113258757996588) (lf 6789140487533087719438) (lf 3020038157)) (node (lf 12416622771) (lf 1080989262411497479) (lf 7969849220534656024624) (lf 12416622771)) (node (lf 66526426882133) (lf 7896134305132256542774) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 1022439170734014478) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 7231871355800711905300) (lf 963853893275631750)) (node (lf 2072763) (lf 963882476215304236) (lf 2072763) (lf 2072763)) (node (lf 6510223393) (lf 1080966172667232314) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 1022424878290599968) (lf 3416479) (lf 3416479))) (node (node (lf 6375858191) (lf 102263641817146) (lf 7010555464011580047382) (lf 6375858191)) (node (lf 4899528773) (lf 918836583665713198) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 8855401038958056620110) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 1044959922616074328) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3539315) (lf 990910674673270796) (lf 188423)) (node (lf 26941055082509) (lf 138547525812308) (lf 7231979448788838760480) (lf 26941055082509)) (node (lf 5704933395) (lf 8855364995867386429492) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 9150621011627589025888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113259295359110) (lf 126450682658821) (lf 7305793436785970806798) (lf 113259295359110)) (node (lf 101717107957911) (lf 1135043454465704056) (lf 990899682509619256) (lf 101717107957911)) (node (lf 1117012018962432152) (lf 1035927976699183158) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130743) (lf 81370504888340) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780631) (lf 1080962874132037637) (lf 990896381558767636) (lf 10805780631)) (node (lf 12819316918) (lf 125351037141036) (lf 12819316918) (lf 12819316918)) (node (lf 1859747) (lf 9298239979323086733370) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 1022413883576811558) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1135009369605242938) (lf 120956346040342) (lf 11476967587)) (node (lf 1663051) (lf 1080976068271767598) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 9298239990318203011150) (lf 893027) (lf 893027)) (node (lf 3244363) (lf 6051198665889813790732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1106053) (lf 3441023) (lf 6493929531958414721038) (lf 1106053)) (node (lf 1450033) (lf 1135024762902249558) (lf 1044923081460154400) (lf 1450033)) (node (lf 52232775720983) (lf 1035926877187555380) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 1022401787203895308) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 100064618266670) (lf 7969669061156398088212) (lf 11879456909)) (node (lf 31339772813337) (lf 927840484519739436) (lf 990910678028714046) (lf 31339772813337)) (node (lf 53332690034767) (lf 918836584605384762) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905641238713) (lf 1022425977131155478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403070090) (lf 100064484294710) (lf 8560289130689348747284) (lf 10403070090)) (node (lf 13624729795) (lf 138546787336236) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 8412679180088710447180) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1130507972423172152) (lf 3309861) (lf 3309861))) (node (node (lf 1026913085091496068) (lf 1035940073541779532) (lf 990882088310046746) (lf 1026913085091496068)) (node (lf 12249124497688531386380) (lf 1080981565829988398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 1035951066443415636) (lf 2056431) (lf 2056431)) (node (lf 3359063) (lf 5903651734897633214476) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 7010501415318493364236) (lf 548883)) (node (lf 7046766631) (lf 1117005965339246597) (lf 8560145018799807512602) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 8264961099116549947444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 9150593984532266614870) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 100059182366725) (lf 6051252710184853962766) (lf 9597722763)) (node (lf 12282388627) (lf 1026943869269082208) (lf 990888686185218086) (lf 12282388627)) (node (lf 135804653068487) (lf 8264979114614571089974) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 1130488178395004942) (lf 8121131109) (lf 8121131109))) (node (node (lf 810731505810817156) (lf 136347495284741) (lf 8191075026037589147668) (lf 810731505810817156)) (node (lf 1414164371814629418) (lf 1135007169977434156) (lf 1044957166320730192) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 1116994970223018042) (lf 123160269340878) (lf 123160269340878)) (node (lf 1024113) (lf 1130522264061280282) (lf 1024113) (lf 1024113))) (node (node (lf 4228128783) (lf 918836587491065914) (lf 720658409120333846) (lf 4228128783)) (node (lf 118211393167559) (lf 1035926877187244078) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 9298276018015710412876) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 124807857963078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7305766414088694906892) (lf 1597603)) (node (lf 15637881001) (lf 125353251864660) (lf 7010510433512864399392) (lf 15637881001)) (node (lf 62127843434573) (lf 918833285667848244) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1135032458745249882) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787531) (lf 9060384812) (lf 8191093037137563779086) (lf 112709673787531)) (node (lf 12416622741) (lf 1135032459349426276) (lf 990900781484392496) (lf 12416622741)) (node (lf 103972048137830297584074776) (lf 9298086854736732602422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023543) (lf 1022401787740766228) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 98964972666932) (lf 7231916391796985692180) (lf 1253401)) (node (lf 1564735) (lf 1035940071326973996) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 8486511182484352008250) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 124809335013408) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613441822734) (lf 1026922978548154426) (lf 828744800177422358) (lf 10551960982613441822734)) (node (lf 5436416069) (lf 102260621656110) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 1026933971449757774) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 1044959923018727518) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8560289126291302236172) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1026938371710943318) (lf 990896382364074016) (lf 90673421184014633310388236)) (node (lf 117661905731730) (lf 1008905279020630068) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507124990128) (lf 9298276029010826690656) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473615) (lf 131950321729580) (lf 120955809169422) (lf 3288473615)) (node (lf 105015642841239) (lf 102258474074156) (lf 999900278654894136) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 8412724203990356328502) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1117028512710705334) (lf 1022439171136667668) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12416393365) (lf 1135006070465789957) (lf 990899680093700116) (lf 12416393365)) (node (lf 12819308721) (lf 138546787287084) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280612) (lf 8855365009061525962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391773) (lf 1130512369261789222) (lf 3391773) (lf 3391773))) (node (node (lf 12013887651) (lf 112155823800325) (lf 8560289131788860375062) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 963883575726948398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909387) (lf 1026938369496236116) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 7231790286609372577804) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3244417) (lf 7305586271203111387150) (lf 1646727)) (node (lf 11216124826914795094032) (lf 125353251864666) (lf 7010510435711887654948) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 8412724202890844700724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 792710506875322380) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 112159112134702) (lf 6051225691885624573972) (lf 1812127763)) (node (lf 94300641405253634983526424) (lf 1008905279020367916) (lf 1044956072580546622) (lf 94300641405253634983526424)) (node (lf 6510338135) (lf 8855355991966666555450) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 1022439171270885398) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 100064618561590) (lf 6789095455934860443670) (lf 102264984453258)) (node (lf 46734412161093) (lf 1117015860944044076) (lf 46734412161093) (lf 46734412161093)) (node (lf 108202919607636519910162470) (lf 9298122895628379537484) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3391789) (lf 1022435875017654328) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1117004866700378188) (lf 990883187821690906) (lf 1368103)) (node (lf 112713566560397) (lf 131948912263214) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 1035953265466703956) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 7010456379322219577356) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 7231871351402665394188) (lf 1204357)) (node (lf 3825606697) (lf 1135020364721520718) (lf 120956614475802) (lf 3825606697)) (node (lf 113813078204559) (lf 7527109350565335220276) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 8855473100950141190230) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 102263641554988) (lf 7231844330904412749838) (lf 10403045515)) (node (lf 1482805) (lf 1080987064797626464) (lf 855775194034716710) (lf 1482805)) (node (lf 9076798002144061571270) (lf 9150422830154240180278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 1130494775464869902) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966248267908) (lf 138547391594542) (lf 7010501419716539875348) (lf 98966248267908)) (node (lf 11584834533905444192282) (lf 102260621656108) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338137) (lf 8412679170193105797178) (lf 6510338137) (lf 6510338137)) (node (lf 925793) (lf 1130525562596212762) (lf 925793) (lf 925793))) (node (node (lf 4228079639) (lf 927843786880041018) (lf 8560009908611962896406) (lf 4228079639)) (node (lf 127008023044291) (lf 837769590141796398) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 1035941170838667342) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359031) (lf 124809065988176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3285391) (lf 8191210129628363997196) (lf 172037)) (node (lf 3154468899) (lf 131948912214021) (lf 792721500716531744) (lf 3154468899)) (node (lf 101553901283135817486237712) (lf 8412634130898297126964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1117024657037197402) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112159850864772) (lf 8926216236) (lf 7010591488410552565774) (lf 112159850864772)) (node (lf 1499191) (lf 1117019160485757030) (lf 999920075367235632) (lf 1499191)) (node (lf 123709622509721) (lf 1026920777310175286) (lf 123709622509721) (lf 123709622509721)) (node (lf 974951) (lf 792714904921833492) (lf 974951) (lf 974951))) (node (node (lf 5972893719) (lf 98965106933812) (lf 8560081965106489327636) (lf 5972893719)) (node (lf 4228341807) (lf 113255738097708) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 8486529196882861523002) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260681) (lf 1044959918857977888) (lf 3260681) (lf 3260681))) (node (node (lf 794657) (lf 1080966172666970117) (lf 7969849206241004863510) (lf 794657)) (node (lf 7047094345) (lf 1080966172666970158) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803241) (lf 1135020364117262414) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 6124958620587021942796) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3416479) (lf 6051198666989325418510) (lf 139269)) (node (lf 34637904994343) (lf 1080981567239487574) (lf 882793493264105504) (lf 34637904994343)) (node (lf 12544308436063486623812) (lf 1116991671688134708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 9150666050922397696102) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 136348502523948) (lf 999920073085534222) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 123151745138732) (lf 8560289150480558047288) (lf 7010591510958326464662)) (node (lf 138553499295948) (lf 9298185933928534933558) (lf 138553499295948) (lf 138553499295948)) (node (lf 8121032793) (lf 1022405086409916438) (lf 8121032793) (lf 8121032793))) (node (node (lf 14564139161) (lf 837769595174993974) (lf 8191246162823429537812) (lf 14564139161)) (node (lf 1515681) (lf 1035945568885194796) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 1008918473160163404) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408159) (lf 1022418282294476848) (lf 3408159) (lf 3408159))) (node (node (lf 55528894275619) (lf 112156226453509) (lf 7231844337501482516506) (lf 55528894275619)) (node (lf 13893198019) (lf 1135020364117164078) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1135024762163740756) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 8191020978444014092300) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646725) (lf 113258757996549) (lf 8559964868217642598414) (lf 1646725)) (node (lf 131953274978448) (lf 131948912263173) (lf 8191147092427720228900) (lf 131953274978448)) (node (lf 122610110882003) (lf 8855464075059188760628) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 1022424876948422668) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 8926167086) (lf 693635711844433940) (lf 14161191059)) (node (lf 136901614297269) (lf 1116991671687872556) (lf 8191246189211708604484) (lf 136901614297269)) (node (lf 6376087639) (lf 927843783860142138) (lf 6376087639) (lf 6376087639)) (node (lf 2072827) (lf 1130491477735243802) (lf 2072827) (lf 2072827))) (node (node (lf 2214764557) (lf 1026920779659116598) (lf 693636811356061718) (lf 2214764557)) (node (lf 97926090784102505085681668) (lf 1117018059967332396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1117004865827717196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522861) (lf 1022424880303865918) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 990888685379911706) (lf 88858040197222780681601030)) (node (lf 130306960629901) (lf 1117015860944044078) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 1080990361923141716) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3293529) (lf 8191048000041778364428) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 792710505600253964) (lf 1204359)) (node (lf 11879653543) (lf 8926216276) (lf 8191327230915257237530) (lf 11879653543)) (node (lf 131405532684431) (lf 837768492777685044) (lf 131405532684431) (lf 131405532684431)) (node (lf 925807) (lf 1026943867054456922) (lf 925807) (lf 925807))) (node (node (lf 13624369291) (lf 112159246352428) (lf 990879888481452046) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 1135030260460388448) (lf 999920074696146982) (lf 11363716797751741530132)) (node (lf 9076798002144061472918) (lf 8412634131997808754742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 124804099866638) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 837768495663366196) (lf 8191093040436098662420) (lf 118207768879251)) (node (lf 12550824091) (lf 1080966172666970156) (lf 12550824091) (lf 12550824091)) (node (lf 6510338081) (lf 9298122885732774887482) (lf 6510338081) (lf 6510338081)) (node (lf 1729450434685173856) (lf 1022413883174158368) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 6375858203) (lf 963872583764852794) (lf 8191093041535610290198) (lf 6375858203)) (node (lf 8486466154191170060422) (lf 1026920777309929518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 963883575995449422) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506487) (lf 138003608223824) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3391859) (lf 8191246158425383026700) (lf 1220741)) (node (lf 12550758563) (lf 136347495596039) (lf 7010591498306157215776) (lf 12550758563)) (node (lf 1728595) (lf 927840484922605620) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8855464099248444571744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174434898054) (lf 125351036813317) (lf 7969849201842958352398) (lf 79174434898054)) (node (lf 34638307581975) (lf 1135039055815114757) (lf 7969849224932702535736) (lf 34638307581975)) (node (lf 136904298930329) (lf 8486466144289054965814) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798647) (lf 1022421578950361108) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 1026919677798285317) (lf 7231979442191768993812) (lf 3825475609)) (node (lf 4228309039) (lf 1135020364117164076) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 8855473085556978401338) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1022424878559035428) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1116994970222804997) (lf 7305793441184017317910) (lf 1335331)) (node (lf 15638012103) (lf 112155823800366) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 9298185947122674466894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162439) (lf 990869992742436876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3539325) (lf 8191020979543525720078) (lf 598033)) (node (lf 91277957943850287122169894) (lf 1117010364258517078) (lf 990900780410650656) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 8855401024664405458996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 1022395190134030348) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 98964972404782) (lf 6051207677487115059220) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 138546786975788) (lf 8191246185913173721150) (lf 9076653869361651826838)) (node (lf 16913244364) (lf 9298239977124063477814) (lf 16913244364) (lf 16913244364)) (node (lf 113643491687329514818043960) (lf 1130494776001740822) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 745499) (lf 927841584031383557) (lf 990910675210141716) (lf 745499)) (node (lf 4765294659) (lf 125351037190188) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1117004865827668044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 138003474677808) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 1008918475777507404) (lf 990879889286758426) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 131948912214062) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 131948912263252) (lf 2056429) (lf 2056429)) (node (lf 3424597) (lf 6124994649384040972300) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384601) (lf 138547525812229) (lf 6493947546356924235790) (lf 1384601)) (node (lf 3557187619) (lf 136348368306266) (lf 7969849213937586257956) (lf 3557187619)) (node (lf 135804653084887) (lf 9298194940028278063156) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 124809334849548) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 9060433966) (lf 6051252713483388846100) (lf 12013756563)) (node (lf 136901614297257) (lf 100061195714604) (lf 120959567265862) (lf 136901614297257)) (node (lf 778331) (lf 9150512904345811009594) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 1130504671874973722) (lf 16980549853) (lf 16980549853))) (node (node (lf 156132798791692) (lf 1080963975053443126) (lf 8559982887014198624278) (lf 156132798791692)) (node (lf 8412634141899923931268) (lf 1135033558256893996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 9298167931624653324364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 1022439173955239998) (lf 3457327) (lf 3457327))) (node (node (lf 819747502366670982) (lf 963883579015348302) (lf 990893083426488346) (lf 819747502366670982)) (node (lf 1062970472097464460) (lf 1135033558256893998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 1135043453861691476) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 7010483400919983849484) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 8191075021639542636556) (lf 155659)) (node (lf 2751782949) (lf 1080977167783411717) (lf 7969849208440028119066) (lf 2751782949)) (node (lf 52232238784527) (lf 7527091336166825705524) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 8412724221582542372950) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 98964972404780) (lf 7969687072256372719630) (lf 1006739467)) (node (lf 12148170915) (lf 138546787336199) (lf 999920074561929252) (lf 12148170915)) (node (lf 122609976631495) (lf 837769591886659638) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1022399588314824718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704458261) (lf 126452897726510) (lf 720657309608706068) (lf 5704458261)) (node (lf 16711622809) (lf 1035927976698888236) (lf 999917870841004112) (lf 16711622809)) (node (lf 123160269340878) (lf 1026922976333430842) (lf 123160269340878) (lf 123160269340878)) (node (lf 778303) (lf 84669039771674) (lf 778303) (lf 778303))) (node (node (lf 2214780943) (lf 1135007170581987382) (lf 7010483406417541988374) (lf 2214780943)) (node (lf 56630687948871) (lf 837768490630152238) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 9298194953222417596492) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 124809335308356) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3342697) (lf 990893082486964236) (lf 1597579)) (node (lf 15637749925) (lf 123151745449991) (lf 7010501426313609642016) (lf 15637749925)) (node (lf 1071978770998050958) (lf 9150422829054728552500) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 909391) (lf 1035953265466703962) (lf 909391) (lf 909391))) (node (node (lf 5167521805) (lf 5637505029) (lf 7010501416418004992014) (lf 5167521805)) (node (lf 12148170917) (lf 1117018059967332357) (lf 990896383437815856) (lf 12148170917)) (node (lf 66526963769431) (lf 927841584836886582) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 1130525561790906382) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026202252887867526) (lf 918833289090400308) (lf 990883187419037716) (lf 7896026202252887867526)) (node (lf 16980074677) (lf 112156226453548) (lf 16980074677) (lf 16980074677)) (node (lf 123710025212121) (lf 1116994970223067194) (lf 123710025212121) (lf 123710025212121)) (node (lf 3449251) (lf 1022425977802244128) (lf 3449251) (lf 3449251))) (node (node (lf 10551960966120767406094) (lf 1008908577555300357) (lf 990888685111476246) (lf 10551960966120767406094)) (node (lf 5436416071) (lf 927843783054671918) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 9150548944137946316878) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 124809469722718) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3252619) (lf 8191327223218675843084) (lf 319495)) (node (lf 59926403915789) (lf 117653784674309) (lf 7305766425083811184672) (lf 59926403915789)) (node (lf 6107619411) (lf 9298086853637220974644) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990184) (lf 9298194964217533874272) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 126452763508780) (lf 882783597659455502) (lf 1187857)) (node (lf 101717107859607) (lf 1135043454599921784) (lf 8191237175415384080440) (lf 101717107859607)) (node (lf 1117015867454455960) (lf 1080963973643976758) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577781975) (lf 124804502519828) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1080962875541815348) (lf 8191210134026410508308) (lf 12416393367)) (node (lf 1564857) (lf 126450682986540) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 9298276008120105762874) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1130507971215212582) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 1135009369739460666) (lf 999881586957221910) (lf 12013838499)) (node (lf 5302231115) (lf 1117004865827602478) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 9298276019115222040654) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 6493920523659648335884) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3473791) (lf 6789077437138304417806) (lf 1187975)) (node (lf 26941189365777) (lf 123151745499141) (lf 990910676015448096) (lf 26941189365777)) (node (lf 48934106488855) (lf 1080962874132348980) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 1022405085738827788) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 102258474074117) (lf 990874391325884436) (lf 11879587985)) (node (lf 66524279136309) (lf 98961684070444) (lf 8191327250706466537534) (lf 66524279136309)) (node (lf 6510338139) (lf 8265060181606887161914) (lf 6510338139) (lf 6510338139)) (node (lf 136904835801273) (lf 124804636737558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12483518610) (lf 963870381587218437) (lf 5903651740395191353366) (lf 12483518610)) (node (lf 14161600707) (lf 1026943867054456876) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8486466156383682871372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 1022424879901212728) (lf 3162407) (lf 3162407))) (node (node (lf 8412526037914533249156) (lf 1080976069681348684) (lf 8191093043734633545754) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 1135024762163740718) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1080987063388209236) (lf 1958091) (lf 1958091)) (node (lf 3408215) (lf 6125012663782550487052) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 990882087370522636) (lf 548899)) (node (lf 3288670245) (lf 1117005966212005966) (lf 990899680496353306) (lf 3288670245)) (node (lf 100949364644900102929432590) (lf 8412535051706494795828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 9298167937122211463254) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 100064484048940) (lf 6493974567954688507918) (lf 10403029131)) (node (lf 12550824099) (lf 1026943869403299936) (lf 7010591501604692099110) (lf 12550824099)) (node (lf 122609976533143) (lf 8412553067204515938358) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 1022405085873045518) (lf 8121131093) (lf 8121131093))) (node (node (lf 83572884127876) (lf 136348368306222) (lf 6125057704176870785044) (lf 83572884127876)) (node (lf 1414164371814629402) (lf 918836583665713196) (lf 999920078051590232) (lf 1414164371814629402)) (node (lf 14967029966) (lf 1135009369000935482) (lf 14967029966) (lf 14967029966)) (node (lf 1024097) (lf 124809334964250) (lf 1024097) (lf 1024097))) (node (node (lf 6375612431) (lf 918836587625283642) (lf 7969714098252183502870) (lf 6375612431)) (node (lf 127007486189767) (lf 1080962874132037678) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 113255738146894) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 1022435875957178438) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 855760900383555596) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126450682986501) (lf 990883188224344096) (lf 1400875)) (node (lf 62128917192781) (lf 7896125296833490157620) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 1080990361923141722) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174300680324) (lf 117653515894789) (lf 990883187016384526) (lf 79174300680324)) (node (lf 101716973625493) (lf 1135032459483644004) (lf 120958090870832) (lf 101716973625493)) (node (lf 103972048137830297449857048) (lf 963870381587464246) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991351) (lf 1022405086275698708) (lf 991351) (lf 991351))) (node (node (lf 1677910037) (lf 98962086723589) (lf 792714903646765076) (lf 1677910037)) (node (lf 34638576148527) (lf 1080976068271767596) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958095064) (lf 8855446063959214129210) (lf 123709958095064) (lf 123709958095064)) (node (lf 3383707) (lf 138003474546720) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 1026922978682372154) (lf 990893083158052886) (lf 1318945)) (node (lf 5973286981) (lf 1008908577555300398) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 1035941170838716494) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 5682236762817187397644) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3219847) (lf 5534689832924518449166) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1026938371845161046) (lf 8191210140623480274976) (lf 11068532859376786292748)) (node (lf 48933972369477) (lf 1026919677798547508) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507124957360) (lf 9298194966416557129828) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5435957263) (lf 131948911886343) (lf 999877188910710798) (lf 5435957263)) (node (lf 100617327796375) (lf 112155286683692) (lf 990910677626060856) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 8855446061760190873654) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2039929) (lf 1044959918052671508) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 8191237155624174780436) (lf 14563877013)) (node (lf 12819308705) (lf 117653784674348) (lf 12819308705) (lf 12819308705)) (node (lf 107598382910851810972958756) (lf 9298086866831360507980) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440925) (lf 137999850012710) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 112159112200268) (lf 6493974574551758274586) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 113255738097710) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 1035945568885194836) (lf 909355) (lf 909355)) (node (lf 3408207) (lf 666609716033650700) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 3277185) (lf 675618014800035854) (lf 1187973)) (node (lf 11216124826914660876304) (lf 125353386082394) (lf 7231871364596804927524) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 1022413881831981068) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 112159246352430) (lf 6493947549655459119124) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 1026919677798285356) (lf 8560289153779092930622) (lf 11511308765289750265880)) (node (lf 6510338127) (lf 9150503897146556252218) (lf 6510338127) (lf 6510338127)) (node (lf 9187586568371679461560) (lf 1130525562327777302) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214813717) (lf 1008906381149601846) (lf 7010456384819777716246) (lf 2214813717)) (node (lf 55530505183301) (lf 1135030259721961516) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 1008918473160212556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 124809335210040) (lf 3440941) (lf 3440941))) (node (node (lf 56628003282983) (lf 1117004866834595916) (lf 8191102050933888303130) (lf 56628003282983)) (node (lf 121509793849485) (lf 136347495645230) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 1080989262411497556) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 693631313797922828) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 990883186882166796) (lf 1335429)) (node (lf 7046832169) (lf 1135020364855738446) (lf 999883785980477466) (lf 7046832169)) (node (lf 122609439694991) (lf 7600896326860307644468) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 9150666042126304673878) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 112155286667269) (lf 7305631307199385174030) (lf 11476787339)) (node (lf 31339638579221) (lf 1080987064931844192) (lf 990896382766727206) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 9297996782744185028662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 1022413881966198798) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 138547525812270) (lf 7231862348601457147924) (lf 1237015)) (node (lf 12819325107) (lf 1008908577555300396) (lf 12819325107) (lf 12819325107)) (node (lf 53332690018337) (lf 8486466146488078221370) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389599345) (lf 1044959918455324698) (lf 8389599345) (lf 8389599345))) (node (node (lf 6375563287) (lf 102260219002885) (lf 6125057705276382412822) (lf 6375563287)) (node (lf 127008023109831) (lf 100061195714606) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487591464) (lf 1080977167783460942) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 15235514448) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3482023) (lf 8560145011103226118156) (lf 303109)) (node (lf 3959808043) (lf 131950321729620) (lf 990888685782564896) (lf 3959808043)) (node (lf 101553901350691461298487312) (lf 8486421107193269551156) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 1135039055815114842) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 9060433964) (lf 990893082621181966) (lf 1171471)) (node (lf 34638441930791) (lf 1135033558256893957) (lf 1044956071641022512) (lf 34638441930791)) (node (lf 136903762043081) (lf 1035927976699134006) (lf 136903762043081) (lf 136903762043081)) (node (lf 974935) (lf 1022413882368851988) (lf 974935) (lf 974935))) (node (node (lf 2214797333) (lf 1008905279020367877) (lf 7010591491709087449108) (lf 2214797333)) (node (lf 4228341807) (lf 1008919572671741996) (lf 4228341807) (lf 4228341807)) (node (lf 123709958062240) (lf 8855464078357723643962) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293449) (lf 1022408385884373028) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1080966174076698682) (lf 990896381692985366) (lf 15100813465)) (node (lf 7047159881) (lf 1116994970222805038) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 8412724217184495861838) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 6493893502061884063756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3441021) (lf 6124985643284297842702) (lf 204805)) (node (lf 26941189316623) (lf 1080981565829988359) (lf 990899680899006496) (lf 26941189316623)) (node (lf 12544182333624451366932) (lf 1135006070466052148) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 9298240003512342544486) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 138546786959365) (lf 8560289127390813863950) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 125351036829740) (lf 990899682912272446) (lf 9076653869361651925158)) (node (lf 15034196172) (lf 8855473083357955145782) (lf 15034196172) (lf 15034196172)) (node (lf 8121032761) (lf 1130491477466808342) (lf 8121032761) (lf 8121032761))) (node (node (lf 7969822190145161576596) (lf 837769595309211702) (lf 120956211822612) (lf 7969822190145161576596)) (node (lf 1450145) (lf 1080981565829988396) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 1026932871938080844) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490079) (lf 1022424879364341808) (lf 3490079) (lf 3490079))) (node (node (lf 55528894308389) (lf 112159112249420) (lf 7305631313796454940698) (lf 55528894308389)) (node (lf 13893197963) (lf 6040485934) (lf 13893197963) (lf 13893197963)) (node (lf 13355938164704931299370) (lf 123151745499220) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3342673) (lf 5682272791614206427148) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253521) (lf 9060384773) (lf 5903651735997144842254) (lf 1253521)) (node (lf 1466419) (lf 131950321729626) (lf 7010591500505180471332) (lf 1466419)) (node (lf 119311441748167) (lf 9150611980239078457396) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 1022425976460066828) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 117653515911173) (lf 7969687075554907602964) (lf 10403111059)) (node (lf 12416639145) (lf 1135006070465789996) (lf 999906875724660804) (lf 12416639145)) (node (lf 6376087639) (lf 8412643141396086767674) (lf 6376087639) (lf 6376087639)) (node (lf 2056379) (lf 1022407285701640218) (lf 2056379) (lf 2056379))) (node (node (lf 156132798840852) (lf 1035927978779656246) (lf 7969687076654419230742) (lf 156132798840852)) (node (lf 125907840311491) (lf 1135032458745249836) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 1135019264605634636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 124807321092158) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 113255335444485) (lf 8191147086930162090010) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1135030259721961518) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1135033558256894036) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 6051252709085342334988) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 990888684440387596) (lf 1335431)) (node (lf 12416524455) (lf 6040485895) (lf 999920073890840602) (lf 12416524455)) (node (lf 131406606491791) (lf 8264979113515059462196) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 1035951066443415642) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 113254932512773) (lf 8191075022739054264334) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 1035953267547095140) (lf 7010591507102250238000) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 8486421108292781178934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1022435872199081998) (lf 16980582645) (lf 16980582645))) (node (node (lf 118209782161559) (lf 837768490630152199) (lf 8560027921910960783380) (lf 118209782161559)) (node (lf 12550758555) (lf 1116994970222805036) (lf 12550758555) (lf 12550758555)) (node (lf 6510288977) (lf 1008908577555562554) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 1022418281220735008) (lf 3162371) (lf 3162371))) (node (node (lf 4228046863) (lf 963872583899070522) (lf 747680006884605974) (lf 4228046863)) (node (lf 8486466157489772093574) (lf 1080963973643681838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803303) (lf 8265105228598277226574) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178809) (lf 127558583386192) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1351813) (lf 3424627) (lf 120955674951692) (lf 1351813)) (node (lf 12550758539) (lf 136348502523988) (lf 990893083829141536) (lf 12550758539)) (node (lf 5839167571) (lf 927840485325258804) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 9150612004428334268512) (lf 7583965233) (lf 7583965233))) (node (node (lf 927820697673220230) (lf 125353251864620) (lf 990896381156114446) (lf 927820697673220230)) (node (lf 93696104730989123407855654) (lf 1135039056419192944) (lf 990896383974686776) (lf 93696104730989123407855654)) (node (lf 1117015867454570696) (lf 8855401025763917086774) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 1022424877485293588) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1026919680013271092) (lf 7305766418486741418004) (lf 5972959257)) (node (lf 516151) (lf 117653516222508) (lf 516151) (lf 516151)) (node (lf 1876195) (lf 9150620990736868098106) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 124809335046180) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1116994971095728186) (lf 8191237156723686408214) (lf 2617548835)) (node (lf 14564270277) (lf 963882476215304238) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 8855473096552094679118) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 8190993956846249820172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3359103) (lf 5682272792713718054926) (lf 598041)) (node (lf 91277957943850287122169870) (lf 1117010364392734806) (lf 8191246169420499304480) (lf 91277957943850287122169870)) (node (lf 12544308436063486509076) (lf 9298122882434240004148) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 666609717308719116) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 98965106622510) (lf 6124994653782087483412) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 819754091852234796) (lf 972881979022901310) (lf 9076653868811560468630)) (node (lf 138553499295948) (lf 9298276005921082507318) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456473) (lf 1130504671606538262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107389979) (lf 927841587722567734) (lf 8191327227616722354196) (lf 6107389979)) (node (lf 13356277955) (lf 126450683035692) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1135019264605585484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195173) (lf 1044959919931719728) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 1026932874152804428) (lf 8191075029336124031002) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 136347495596078) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 136347495645268) (lf 1941707) (lf 1941707)) (node (lf 3473749) (lf 7010438364923710062604) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646745) (lf 3087368197) (lf 7010456380421731205134) (lf 1646745)) (node (lf 3557187603) (lf 136347495645191) (lf 990896382632509476) (lf 3557187603)) (node (lf 122610110881943) (lf 9298239976024551850036) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 138003474382860) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 123154228576302) (lf 6125039689778361270292) (lf 14161240211)) (node (lf 16711622837) (lf 963870381587218476) (lf 990910678565584966) (lf 16711622837)) (node (lf 6376054863) (lf 9298086856935755857978) (lf 6376054863) (lf 6376054863)) (node (lf 16980484317) (lf 1022421579353014298) (lf 16980484317) (lf 16980484317))) (node (node (lf 2214813719) (lf 1080963975187660854) (lf 6051252714582900473878) (lf 2214813719)) (node (lf 1026930679425286276) (lf 1117024657037197356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 8486529206778466173004) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506479) (lf 1130525565012131902) (lf 3506479) (lf 3506479))) (node (node (lf 1035920284480454790) (lf 113258623877198) (lf 8191183115727181119514) (lf 1035920284480454790)) (node (lf 1062970472097415308) (lf 1117024657037197358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194605) (lf 1008923970718351446) (lf 7584194605) (lf 7584194605)) (node (lf 3473755) (lf 7231844329804901122060) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286731) (lf 3375461) (lf 6125057699778824273932) (lf 286731)) (node (lf 3288670247) (lf 1080977169192976462) (lf 990896381961420826) (lf 3288670247)) (node (lf 43435743043599) (lf 819754093865517108) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 8486511197877514797142) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 98959536521223) (lf 990876589946519566) (lf 1812045835)) (node (lf 12550856883) (lf 138547525812314) (lf 8560289139485441769508) (lf 12550856883)) (node (lf 122609976631447) (lf 7896044233139708969014) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1130485979371716622) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 131950321729582) (lf 7969714097152671875092) (lf 46732801155093)) (node (lf 9150418326558640242840) (lf 1080963973643681836) (lf 122060555403344) (lf 9150418326558640242840)) (node (lf 15034212566) (lf 1035930175722389562) (lf 15034212566) (lf 15034212566)) (node (lf 1720439936224313406) (lf 124804905173018) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4228128791) (lf 1135007170716205110) (lf 7231844335302459260950) (lf 4228128791)) (node (lf 98530627489893313900199942) (lf 98961684070446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 9150666036628746534988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 1022439174357893188) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3359083) (lf 8191183108030599725068) (lf 1335443)) (node (lf 12416589993) (lf 123154362794068) (lf 990882088712699936) (lf 12416589993)) (node (lf 1071978770998018190) (lf 9297996781644673400884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 909359) (lf 1080989262411497562) (lf 909359) (lf 909359))) (node (node (lf 5167751181) (lf 8926167084) (lf 7231862345302922264590) (lf 5167751181)) (node (lf 12148170901) (lf 1117018060839911524) (lf 8191210149419573297200) (lf 12148170901)) (node (lf 66526963769429) (lf 8265069186607118663734) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 1044959917650018318) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870386017198214) (lf 927840488210939956) (lf 8191102047635353419796) (lf 963870386017198214)) (node (lf 2072757) (lf 1008918473160097836) (lf 2072757) (lf 2072757)) (node (lf 123710025212065) (lf 1135009369000984634) (lf 123710025212065) (lf 123710025212065)) (node (lf 3482023) (lf 124805307826208) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613844508694) (lf 1008908580172857402) (lf 8191147084731138834454) (lf 10551960982613844508694)) (node (lf 5973286983) (lf 102260219002926) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 9298122896727891165262) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326265) (lf 138003609256030) (lf 3326265) (lf 3326265)))) (node (node (node (lf 581639) (lf 3424633) (lf 999920072951316492) (lf 581639)) (node (lf 11068262641749675245580) (lf 117656804606038) (lf 855771895499833376) (lf 11068262641749675245580)) (node (lf 14430134467) (lf 963869282075836468) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 9150666047623862812768) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1140973581) (lf 126450682658823) (lf 8191237152325639897102) (lf 1140973581)) (node (lf 135802102669463) (lf 98959536537644) (lf 990900782021263416) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 1116992771199811638) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16577781943) (lf 1022435872601735188) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877015) (lf 1116991671687872517) (lf 8560145015501272629268) (lf 14563877015)) (node (lf 1564849) (lf 131948912214060) (lf 1564849) (lf 1564849)) (node (lf 57731139018789) (lf 7896134317226884448332) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 1022424878693253158) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 927853678659469317) (lf 990910675344359446) (lf 11476983971)) (node (lf 6107537483) (lf 1135019264605519918) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 117653784674388) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 6789068428839538032652) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253511) (lf 3506559) (lf 7010438366023221690382) (lf 1253511)) (node (lf 62125695688749) (lf 123154362794074) (lf 999920074293493792) (lf 62125695688749)) (node (lf 52232641470487) (lf 1116991671688183860) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023669) (lf 1022407284762116108) (lf 2023669) (lf 2023669))) (node (node (lf 792721505079378060) (lf 102263507337262) (lf 8191029990041315360788) (lf 792721505079378060)) (node (lf 66524279119897) (lf 963869282075574316) (lf 8560262132181328658494) (lf 66524279119897)) (node (lf 6510338139) (lf 8412634134196832010298) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521933528) (lf 1022435872735952918) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12483518602) (lf 963870384875814966) (lf 6125012669280108625942) (lf 12483518602)) (node (lf 1613893) (lf 1035951066443415596) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8855401037858544992332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 1130512370469748792) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682161262724) (lf 1080976068271767559) (lf 6494001596149522546714) (lf 1026919682161262724)) (node (lf 12249124497688531337228) (lf 123151745499182) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 1117015860944044116) (lf 1958059) (lf 1958059)) (node (lf 3424599) (lf 6493947545257412608012) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 8191093036038052151308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1117005966346223694) (lf 990900780007997466) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 8855256909476329340980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 8855464093750886432854) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476770955) (lf 102258474057733) (lf 6789122473134578204686) (lf 11476770955)) (node (lf 12550824083) (lf 1035951068523839584) (lf 828753596270444582) (lf 12550824083)) (node (lf 135804653068439) (lf 8486340043499488362550) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 1130491476929937422) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 136348502523950) (lf 6493992585651732906004) (lf 810731505810817156)) (node (lf 1414164371814563866) (lf 102260219002924) (lf 8560289168072744091736) (lf 1414164371814563866)) (node (lf 1843297) (lf 963872580879171642) (lf 1843297) (lf 1843297)) (node (lf 991345) (lf 138003474497562) (lf 991345) (lf 991345))) (node (node (lf 6375858209) (lf 927843783054671877) (lf 990879889018322966) (lf 6375858209)) (node (lf 118211393151171) (lf 1116991671687872558) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1008919572671791182) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506485) (lf 124809335324742) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3506539) (lf 7969849200743446724620) (lf 1089541)) (node (lf 3154485291) (lf 126452763508820) (lf 8191102054232423186464) (lf 3154485291)) (node (lf 101553901350691461298487368) (lf 918833286070501428) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040911055) (lf 1117019159478976602) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 117656804573228) (lf 7010555459613533536270) (lf 918813498284261508)) (node (lf 12148056213) (lf 1080990363332509798) (lf 999895880608383024) (lf 12148056213)) (node (lf 123709622509769) (lf 100061598613558) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 1022407285298987028) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 98964972716084) (lf 990888684977258516) (lf 2214797335)) (node (lf 4228341815) (lf 1117004865827602476) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764448) (lf 9150593969139103825978) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 1022439171941974048) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 1035930177802911802) (lf 8191183113528157863958) (lf 270361)) (node (lf 7047028805) (lf 1026922976333217838) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 1080977167783510094) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473723) (lf 5903597691702104670220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3375485) (lf 5682263785514463297550) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1035945570965700694) (lf 8560145022098342395936) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 1035926877187506228) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506990739632) (lf 9298240002412830916708) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 2214731789) (lf 136347495268357) (lf 990910674807488526) (lf 2214731789)) (node (lf 135802505322663) (lf 5637521452) (lf 8191327247407931654200) (lf 135802505322663)) (node (lf 12765570287405265141786) (lf 9298167919530025418806) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121147449) (lf 1022401787874983958) (lf 8121147449) (lf 8121147449))) (node (node (lf 12416458905) (lf 1135006071204577332) (lf 8560172037099036901396) (lf 12416458905)) (node (lf 12819243169) (lf 1008923970718318636) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 963882476215369804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 124809335062566) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 112159246417996) (lf 6789122479731647971354) (lf 1351717)) (node (lf 13758980291) (lf 1080977167783411758) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 1080981565829988436) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 7969660049559096819724) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 3342721) (lf 990874390923231246) (lf 1253509)) (node (lf 16174686377) (lf 126450683035653) (lf 7305658340891777351716) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 9150593965840568942644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 1022418279878557708) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 113254932529157) (lf 6789095454835348815892) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1035926877187244076) (lf 891820483728162884) (lf 11511308765289616048152)) (node (lf 794719) (lf 9298077849736501100602) (lf 794719) (lf 794719)) (node (lf 1121531562716496056) (lf 1044959918186889238) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214813709) (lf 1026920777309929477) (lf 7231817313704694988822) (lf 2214813709)) (node (lf 55531042054213) (lf 1035953265466703916) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 1026932871938129996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 1022439173552586808) (lf 3457325) (lf 3457325))) (node (node (lf 56628003266595) (lf 1135019264605519877) (lf 7010555466210603302938) (lf 56628003266595)) (node (lf 121509793800333) (lf 138546787336238) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 1117018059967332436) (lf 2056363) (lf 2056363)) (node (lf 3227993) (lf 7969687071156861091852) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 7010555458514021908492) (lf 1597573)) (node (lf 7046897705) (lf 117653516222469) (lf 1044919782925271066) (lf 7046897705)) (node (lf 131406606491847) (lf 837768492375031860) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 9298239994716249522262) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 112159112134700) (lf 720654011073822734) (lf 13624270987)) (node (lf 31339638464533) (lf 1135030259721961477) (lf 8191210143922015158310) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 918834385179476022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 1130504671069667342) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838921751) (lf 819754097153851444) (lf 7305649324896429572116) (lf 5838921751)) (node (lf 12819325099) (lf 1026922976333217836) (lf 12819325099) (lf 12819325099)) (node (lf 6510338129) (lf 8855401027962940342330) (lf 6510338129) (lf 6510338129)) (node (lf 8389599329) (lf 1130531060154433562) (lf 8389599329) (lf 8389599329))) (node (node (lf 4228079631) (lf 102263507550266) (lf 6493992586751244533782) (lf 4228079631)) (node (lf 7896134315035445444742) (lf 100061598367790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 1117005965339295822) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 16846127184) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3539313) (lf 990899679556829196) (lf 565253)) (node (lf 3959775267) (lf 136347495596037) (lf 8191147090228696973344) (lf 3959775267)) (node (lf 101553901350691461298454544) (lf 8855355988668131672116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161873) (lf 1135043453861691482) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301985295) (lf 123151745122309) (lf 8191183109130111352846) (lf 5301985295)) (node (lf 34638441930775) (lf 1135033558861054054) (lf 8560289146082511536176) (lf 34638441930775)) (node (lf 136903762043033) (lf 1080963973643927606) (lf 136903762043033) (lf 136903762043033)) (node (lf 974903) (lf 1022418280415428628) (lf 974903) (lf 974903))) (node (node (lf 3825410069) (lf 1008905281503756340) (lf 990893083023835156) (lf 3825410069)) (node (lf 516155) (lf 1026933971449659436) (lf 516155) (lf 516155)) (node (lf 123709823844512) (lf 9150611983537613340730) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326217) (lf 1022418281489170468) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 1080966172666970119) (lf 8191210135125922136086) (lf 15100813457)) (node (lf 13490512069) (lf 1135009369000722478) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 9150593980134220103758) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 7010402336126691033100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3473789) (lf 7010429358823966933006) (lf 335877)) (node (lf 34637904994319) (lf 1080981567373705302) (lf 8191237162221244547104) (lf 34637904994319)) (node (lf 12544308436063486623764) (lf 963869282344288308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 9298276032309361573990) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 138547391594540) (lf 5682272796012252938260) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 126450682675244) (lf 8191237178713918963774) (lf 9076653869361651925142)) (node (lf 16913268957) (lf 9298194941127789690934) (lf 16913268957) (lf 16913268957)) (node (lf 8120901689) (lf 1022407285433204758) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 918834388467810358) (lf 999880487445594132) (lf 1269787)) (node (lf 12416589985) (lf 1117010363385823276) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 1035940071327039564) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522847) (lf 124806381568048) (lf 3522847) (lf 3522847))) (node (node (lf 55528894341157) (lf 112159246467148) (lf 720660608143589402) (lf 55528894341157)) (node (lf 1679437) (lf 123151745450030) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 125351037190228) (lf 1958125) (lf 1958125)) (node (lf 3375445) (lf 5903633720499123699724) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384593) (lf 131950321729543) (lf 6051225688587089690638) (lf 1384593)) (node (lf 3691421747) (lf 131950455947354) (lf 990893084097576996) (lf 3691421747)) (node (lf 119311441748119) (lf 9298185932829023305780) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 124803965648908) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 117656670355502) (lf 990876590349172756) (lf 12013723795)) (node (lf 12416639129) (lf 837769590141796396) (lf 999920076709412932) (lf 12416639129)) (node (lf 6376087631) (lf 8486430117691059191866) (lf 6376087631) (lf 6376087631)) (node (lf 2072701) (lf 1022408385213284378) (lf 2072701) (lf 2072701))) (node (node (lf 156132798840844) (lf 1035927978913873974) (lf 990876590483390486) (lf 156132798840844)) (node (lf 125907840344261) (lf 1080990361923141676) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 8412724216084984234060) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408175) (lf 1022435875420307518) (lf 3408175) (lf 3408175))) (node (node (lf 127005875314855) (lf 113258623828046) (lf 8560081968405024210970) (lf 127005875314855)) (node (lf 990904631520952460) (lf 1135032458745249838) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194661) (lf 1117024657037197396) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 6493974566855176880140) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 8191147079233580695564) (lf 1597575)) (node (lf 15637749927) (lf 9060434004) (lf 1044956070164627482) (lf 15637749927)) (node (lf 1071978770998051014) (lf 8412553066105004310580) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 909415) (lf 1080987063388209242) (lf 909415) (lf 909415))) (node (node (lf 1155085) (lf 113258623778860) (lf 8560009904213916385294) (lf 1155085)) (node (lf 11363716796102272647188) (lf 1035953267681312868) (lf 990893084902883376) (lf 11363716796102272647188)) (node (lf 1777753) (lf 8855355989767643299894) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 124809334865934) (lf 16712114405) (lf 16712114405))) (node (node (lf 118209782145171) (lf 837768495797583924) (lf 6789149498030877360148) (lf 118209782145171)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1026922976333479994) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 1022421579755667488) (lf 3227907) (lf 3227907))) (node (node (lf 6375530511) (lf 102260621656069) (lf 990883187553255446) (lf 6375530511)) (node (lf 8486466157489704943750) (lf 1116992771199516718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 8412679181188222074958) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211577) (lf 124809335472216) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1613957) (lf 3473779) (lf 999876089399083020) (lf 1613957)) (node (lf 102266058326154) (lf 138546787287045) (lf 8191183119025716002848) (lf 102266058326154)) (node (lf 6107603027) (lf 8265069185507607035956) (lf 6107603027) (lf 6107603027)) (node (lf 111225344864161882050265136) (lf 9298185957018279116896) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 927820697673220230) (lf 125351036813319) (lf 8191210130727875624974) (lf 927820697673220230)) (node (lf 93696104730989123407855638) (lf 1135039056553410672) (lf 8191210153817619808312) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 9298122883533751631926) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 1130511268542185492) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 1035926877187244037) (lf 855765298430066708) (lf 5973155865)) (node (lf 516143) (lf 6040485932) (lf 516143) (lf 516143)) (node (lf 1892579) (lf 9298194943326812946490) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 1022439172210409508) (lf 3162383) (lf 3162383))) (node (node (lf 87650737709102135901454371) (lf 1116994971229945914) (lf 990900779739562006) (lf 87650737709102135901454371)) (node (lf 15638012101) (lf 112156226453550) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 9298194954321929224270) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260743) (lf 5682263784414951669772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3383707) (lf 5903633721598635327502) (lf 598057)) (node (lf 91277957943850287122137102) (lf 1135024762163740677) (lf 120957017128992) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1008905279020679220) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1022398488668962828) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 100059182383109) (lf 6789077440436839301140) (lf 11879456911)) (node (lf 1515577) (lf 837768490630152236) (lf 120959030394942) (lf 1515577)) (node (lf 1826911) (lf 918836584202731578) (lf 1826911) (lf 1826911)) (node (lf 136905775325369) (lf 1130507970141470742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 927841587856785462) (lf 999920073488187412) (lf 6107389979)) (node (lf 13624713411) (lf 131948912263212) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 963882476483821644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227941) (lf 855785090914435128) (lf 3227941) (lf 3227941))) (node (node (lf 125906229436579) (lf 1026932871938015239) (lf 8560009910810986151962) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 138546787287086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 138546787336276) (lf 1941675) (lf 1941675)) (node (lf 3490133) (lf 990874390789013516) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646761) (lf 8925855788) (lf 7231817309306648477710) (lf 1646761)) (node (lf 3959873587) (lf 136348502523994) (lf 8191210142822503530532) (lf 3959873587)) (node (lf 135804250415303) (lf 9298276004821570879540) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1022439170599796748) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 125353251864622) (lf 6493974571253223391252) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 100061598367788) (lf 8191327255104513048646) (lf 136901614280873)) (node (lf 778327) (lf 963872580610719802) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 1130507970409906202) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214813711) (lf 1116992772072472630) (lf 6125039690877872898070) (lf 2214813711)) (node (lf 1026932878448541828) (lf 1135039055815114796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 8855464088253328293964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522863) (lf 1044959920871243838) (lf 3522863) (lf 3522863))) (node (node (lf 8486322021408760414342) (lf 113258758094926) (lf 7231979445490303877146) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1135039055815114798) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 1080981565830021206) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 720652911562194956) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p38355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5084372859d28463e6c7229435096e051c70684f30d66187c37a8d3104c619f43388b6d17ea08c419a93b903d607c416c8ccea86b2a6ca084f9ba8421b942ce94230cfa19c42f685e30dea50d4a0894210b3a1bd427285e30bda19c433e86e5286a508c2d9943b1f3612dc283543da84650842d9943b1f36141c25b94109f373e6c2918f30a8770544072c0e5010150e633e867106560cc419a82d5174150de19a8ba0a86b13940258049009a013c4e28ab905b2108c30f86b3130e285419883c90e0e218442987f9263a290aa10c6710bc619a4a10543183e23d12a11c5e3283716c43224a4ba862508ca0d86690ce21ba42ce85b10b661bac2f1870d1496192aa19ca6d14d602029b5c15f26d5332e0af87fe97e31f5c22b4a4b8cfa19c437a8347149612ec25b81471a5238e45f88e0505ae37843598335087a332c349827f26a5292e1388a4b149b2a2c5468080949750e437a9435286e0cd4258943309e629345259410a87329b45359410a86f240447f9410a86b26b44d59410a8673df42928f78a863178ca17c3510c9550b61988cb2a85712b4399c0610e661fc2a13d4270e6150a621c87ef8fde509e42287d0a84b0d4432347418e821d7e422875ea84719c42f186690b4e508632383510dd1507e432940727f550760a98080a837505c71586f51a720574a0d83371dfd506e2f19419868e192aa0bc6f502c91ffe35a84f3088a13243ff88050f62219c18781678b9a1c1a0b2c16502cd5056258849682cb00840b2541389ee369aa08c27104de0202a07c30f0f66133aa06c27f02be4cc426487b38f661edc400540b846208dc0ec47e790921f9a9afc15d26bd50263db87b2a80f20d440c53b58baa4ed43d753b386624ecaa02c3950af5500e9a0884ea803111427084c6a7ff057c27384caa77714ec9dd53fd81be02f29fdc3850acd10a630480a708514fe6053837107c94fde37a828706820c7a9fac3bf01014fce39980608f4321143d053f18baa102c41488530f991fce3f987a590061e929f7c44508d94fb62ba85ba8e5b1cb43b453eb8c1e19129f4c82d0ba921463498c528e471c8c42853e1a7c21f9a3fbc85f0fed4f9e3139356a7cb01e403e81b8a72b18b432244c180c24e5417744bd81ea04a224dc4bd00fa130224ac49b0cea12529f1c62d0be54f864248862a7bf0f541e9802ca7bb14ec2b653db8a7e18bc1ca86c50b054f6610f82190ab54f5e29f854303f9209e39688270ba94f5637c85d5109e217c41353158ffe4c549ab47298e521ffa9e9c8530ff14f461e883cf00594cfe99f87f8a79f00a40b153cd8b0e15a29e5d3c110c54f262a0854300591f2641a87c8a78f17f421583c5014e0f8a9e2c53d0d4618442ad53c3867e2e3a9d3d3a710b91dfe29d85d510521c8c3bb881510c209842b684090e0d1c9e29d87ab0f5e1c8c3938777102a20b4130856d080e1752395c72b0efd1de63bc93c19092205a9dfc23504b54ef6117826704b54c7e98f85d4a7770e142b647e9903220d43f453b98e0e4e8412d53b78baa1ff49dac83510594ece13f830aa763051c09053af887a11aa9d6c4c707c61fdc42f87c4a56f18f431b92b6a7571c8c3d5830aa7531fdc9d3c85f109d4e9641a877aa74708d419a82610e0e4e863bd883510c94e7e06180c1004201d4091539d81ba037c1ac539b809a07ea9cccaf10e162bd29cbc2ed00c24e563d1873390661cca9c9c28b0d0a03e416b539186ba0e629c7c04d0ae207f29c6c03d043207040f2538b809a086c0fd538981e603c4342538782421b24091538585020b5a085c03b05020a2c085538380761a8408953818cee1a0c249537f88e611ec342537d8a3a18f421b537b8076052c04052598a7e15dc2f952538382078a1b1c04f06c60f341cb5251a4a20e941d19252a4a349641d592508823184c30785b8873f0e7c208839b06ba0fd2208c3b707e90e7e208839ea6f30f342f9537781de042a9bac21305d1122e077814b0215121624584850d094dce02783bb0101498e31c863d24c502b601c80ac8ebb21343ae5371843201340e081fea6df013410d82008f77212c3dd536d8f56214c3a9536ba6ca132c18687f70cae4da63969367909e1be29b2c7a90f621cb4394884f0ffe1324265865526c7171437c5361866602dc0d4535f86224d7633184cca6b7075c392535986060c1404053578d6e0cf438353558d261ad421e9353a6a21be4427872d0f5220e418585d10cc94d462e185c7269f1994185934d907a21243d6534b81da04429a4c337266e4d1e99687068e4b0dc434b80a70a72153c4058725268b1db43e3932b0ba60f929a1c075097d4d0642f87a8a67f1c8c430442988520f141f1532b8c124caa992c5390d32180c992533d8212115a99dc53d0ab14ce63648684a66f0cdc0ac933584620c3a999c3bd0dcd4cc60af8312a65f045c0d35323a6460cdc9975323a6464cbe69d870d06463952991d3230e1a3952996c8612653214c3d55323a6461ea43968749064e31e40ac81b326514cae053824ea65305d40848df2a6470564991532784f20c2a992c1d70a9d4c8e187823116ed4c860af82350992198c189531f90a620a298ec43f098d4c6e1ae83b70d3e0df298cc15f061d4c5e42f885ca62b1ca44335313814e05da1cfc363073d16de11a823115b116d62da807f0b6d) (ReplayFast.packedGroup 6 0x46548508349030a488aa30c6c3050e3ec40fe945f8b3a3da2a2ec539100e1da42a582490b0a516e1318646a8b31e343b7c8350edd515e01c803f07f951561e4931ca8a705c47785451a39a43fc0b88ff6a89f18b4213544d8c461aec0f88726a64f08d49934f638b3a1afc7b1544ba88e07ac131825aa89318b432554478b3a51163158646a4db111427984c88f9f20d43e75149807600e401f913b2486448e0b990289ecf08d41854e71861627869b487a8907711d4342480d807600f44f047ab9d7639c40b98f1e817f3d9c05f859d156e161401f8a4b155614e401d8063002a00f4038891303fa188c3d5880d130a1aec0f8926d221a15a440a88531076448c35082fd05620a0c1a489c3065a49aa891c59d156e261435d803f14962aac29c894d0d3209dc332844f14812036406894d1dab1a8476a480d85f21b0c489807100c602fc2ce801503fa1eac2c2803f14962aac29c869906920b5413a8287138608d446b86030a96201c405880d10be212441a87a90eda1e34188824f02e20a7a3d5c0bf0b3a2adc3118585007e292c5558539007600f48a489850d7607c42b4881510a61eac891894d0d420bf4158828304ea270ca13c235065a0c2a8a4c03f14962aac36182f906920b541409148a7ab0a64803c80d106a1e327b3c0bf0b3a2adc01d803900c6005401e8071122607f49ea9445017e167455b803b007200f4803803f14962aac34c80bf0b0a14e417c942706b2235c19583410c0608bc4e1854b04f23d9c40854278d3214e413188d70c0608bca13854aa88b25343508ed5200f26140f8910d200e05cc91154278492508e40588490ed94f5605f859d156e244c3118585007e292c5558539007600f4a11894d0d420bf476a82b1130a0c8413a86bb03e2235c4e18569045e0cb49ea5423807e292c8918aaaa84315a49eacf9b06154d362f3864aa4df4e943d7514fa11e0a5c8285117a69a19927a5c5030a693b5601d803d05023b523bac85f0ee902fe01e80bf222e19ac29f8ab700c60054038891303fa3cd40f88f4aa22f02fc01f8a4b155619ac33986e911ae075c17e894c9feb08147a84fb185f20d0416a4edb9db600e401e8fb1019e422a76dc039007a3fd205fd1171ed22adc05f86a1129a290401f8a4b1556018c00b80730212452476d9395073145264a6912383ae235a88ec03b007e448c8a48565229d445e7b48063002a01c40fe4ff58192031c7fa4f698c5619127b3d40906153d8e315857c817f02fc9ca8a129e9b1b0425886e6817f00fc5258aab00c6005403888d7017e2adc35f862b0afa1ba417c81fa9e973d144c240bf80e2018c00a856303fa01cc00b83ff07321acc3018913045e004403680bf0c4a00f47a28985067607c47a5872703ae4ecc4a6832113853d2e3598625067607c4850926f080e1dfa7a2c2f90d861ba276dc03b007a447488b85652219292e29e869f0b4e15624f0c2fd0561205e41a880c8fd31fa401c803f284216742c28a4b0a7217b42f186f50c960fe440b85ff0d22278476d4edf8e1a22e276ec70d126d3b6e4cb88a7139a28bc50d82310c3e0f1c9ea49e18d2200ec01e867d0dea19a441689e11316275447586b3087e0cd49a9827f04f2255c4918ed585f20ac2416c6910bfe20a629c83711d26152240bc2630a722a0c4e18ab713e21acc30f8601078e235c4898231066a1754415882d1052212441a8853102e21943bb8ea50e0e09741c184f7016a108c5094ea58c3e159a398c8450e62018274bc437109b509c03047e99496508442687e90bc6192c2c294230cfa19c4334827128224d64375814d1d2e0ac437a83289d2f1a442ff8539039e152c749c80b1092215437c4e8f9016212442a4e879d1e3a94745848d02fa3a1a747c18502fe3b442468f1281cb50ec07286ea92ef3cc47798e8f091a064476a474390961d0a4b3c4bb010103960a780e48fd3178c325859d0b0a14e41a887e892bf214c41d86648fd317b402485e3009e108c026804b0cfa19c433486eb05b21fa44af8edd1db60ad41a38ede92bf17b402485e3009e108c37a895f13260cc44b382b9068e3d8a4b3c04d068e3d124afc95f009a01244b382b91e9a100c74949679ed2100c74b495f809e01347b382b91e951fa624f896b12ee257c30f84f7288a12c44b38445070a1fa2523c9fb09ee291aa22c70d12d9510e274944189ca13cc27b8d9c89d313a46d484fd1bf913a627484ed1b3521362f1884d0c9550fe13582ed0f421e0aa1ece2309e63832a1bc4fb0e0d4eaea1b8c948f2b4eac3ca5439857e218ca1ac8490f2d504e34c883d909220f4332473f90961cfa9b7d36f2826380a9b7c4f309fa36ca426d421284619c4334884d0dd60c149b7541f8d66187c24c941f092d50c6359861f084a108ca0fc4df07061c1c9e58566a6df167433886690dd61bd417c834b28224dbc4e28ab9122a261c19a94309f37501c3d747e98d7211ac3f48566909b5084372859d0b6616145258539284617b42f18f9b097612c4a1a943d28221ad42f685e30dea0124026804f138a2ae4a1c84230c3e1c1ca0f8a148e73213439c543d94c65042a1ac4df286a13cc27b8a631b4e020406f8424a86b137c5438e03010213f406f84251b653e6ea1085b3284617b42f18f9b1c462a1ca1e84df09da13a46d98e03084a12dc06f80809f37)) (q (ReplayFast.packedGroup 6 0xf2a0dfc759037d018639b80608e5f1cd403047218e5e0182007c721001d1c7e38f800ea79b21a438346198c3214ec9e6548189f60cdc0af830d0cc60c3c2e9865d0b9a1c1ca3fc8610ff3214c3fc84ce8a9714e42a5454d8a7215322a7c5390a9d4d6e304935aa763012c9d8480d8d4220329fec04927f951f63079448a8af183ca2b47e98de61fa29c3c04b270d4e3e10d938ea8f708649cd547981c602b29ecc53d27b14e460279390897b012c25e52538432494a245c03b09154dde01d937683fb01340fe41ff809a07fa1cdc04f07350e660278398872f013c1cb439d809e0e72100c04d0401078e01e81e2863f1bd418f40b1807202c20e6c5430399044601d8110821b00ec08640c38092030a2c1c53f0b054d2e01d934a8247012c091412580960492094c04b0251049e02581268183012406040bb809202ea05ec049017902be01c80ae816700e4059410f8076043a090c04b0241044e01d81128ab714f42ad455f8a7a157a2c0c53f0b0115fe29f857e8afb14fc2be457b8a7e15ea0f0c03d03c107a601e81e883cb00f40f241e7807a079a1bdc03f06f50de601f837886ff00fc1bf437d807e0df21c0c03f0701157629e855c8ac314f42b046ff8de61bfa525c60b14954f5e02693d6a63700fc98d547782be4d9498c54758f4a0bb2a39c33f09fe4da238ec71d001d51c606c946f874a3a5aa36c11717c551ae05d8095012e17ca1b2c39b0a820d94342409d8d0a03fc04e54698bd608f411d868528cf111c224802c813b17ac2f4809d2791519630f8568a8c719ac33986e6a743189c28080b726ae4e8413054618d3e169c373545d8c06075c124542189de13ec71154058d8218b429f859d280950560278494a6d3188c9b3c6b30e0d4a4604093730092109a946c5390a763932944d311250a151c97b45598d3e4ccc2ac46f18d82125c33686ea8ddf1bbc33386f0a4d7259c29b5223a062450c0b9924a92cf12e44b3519982da05cc7f85197828e05143755195896e12628bec62d079a109288ed013004e03d40fe82dca1b7457c0b99046a1531b0c2d982fb0dd14296914910b052e48fa851d057227e100c89e50a1a2ae416c2019152a0c342fc970840325b5404e025804d05b93f6684991870322474a4f0c37103f5254e844905b02e23ef2462d1db231e064484d47a98032006c0b141fba29648340b8903683db18b4a0d40bf817e00fc5258063002a01c40f689e10d420bf44068ed504ea19dc0fd86e91ec616143d4881912a60cd419888e09033223443f832d11211ea6462860712a608c418587a90f5e217c41a884f1032404c7ec88fea0273f644b88a9d12eb14ec4ba4fd98d221be24bac6230d7625d24a9c6071356239c4a989af0a721a440f886230d7615a49b48812918b2314446887f112214ec31186bb03e208d4a104edb909e2a3e42f87a9266d278605f81ed065125d60f885689283278499b48f7826e4e5a396c72d0f51217611a815913c20c3a3cbd3270f52217c4ba47798a021c1a2b6c66d08ee1baa0f6c1ed0d420a0c40641ed80c601c400a946103f63d8c01f8a4b03da21740318071002a07ec01c803d007e15b435b879711b624f44a08627045e0cec29c81f1252249ac8088547048615a43bc825a8f2f018c038801503f600ec01c803d0f2e23fc54e833b03e249ac808912104860a5c944835125191e5e303806300e200540fd806f0026075c090833d04ee1a5401e926b23320ae414c87970f2115b601e887f110a22f4462862706761adc34a85ff03e249ac2b686f890bb00f40318071002a07ec036801112e2245c470888d0bfe075c117885d049202ec19f926b04aa429242ec6910bfe1dcc3cbc7b710b61be20f6c06300e20054a3081fb1ec600fc52586cd03da00fc5258071002a018ca3081fb1ec60cac47b88ff127a22f454e822f04ee07c44b4877b8c4e1adc42b8855109e20d4424885f0ef61e5c42e8a4f84c2465416049698c0e240e34a86f891ef01c400a806300de518401e81fb1ec61adc0098121002201b405d832b0bfe1a444b488f711b6250431381f12142240c41a8a2f90ae1be2481c22f0a7200e401f877b1032096c2b482430a8e404a47bc6b7002201b403180bb065600f413b81d7214223dc4818627145e1b04527811720c20d1c12a9196945f1a442ff8539145e429c42f883910ba1994383843b09be13fc5474a2f8d2214e43368a2f12ea217c41c885d0cca1c1c21e84df151f13bc5279415151d23de13b86b7065600ec01c803d0c3e07c476d86c111ee045c7ec90db069205cc8be4edb8d2217fc29c90a3214e217c41c885d0cca1c1c21d84df09fe3b6a853c539100e1e242a582990b0a0b7c37450a38d2214e433688f312ea217c41c885d0cca1c1c21e84df1db713bc47b941511f925d634885ff26cd25a635b801100da018c05d832b1ec600f443f8885118a189c0f890a112ba15b613b853910ae215441a884910321e5c2b68569057a0e0c2c28547052e44724aec69110e317fc37c41ed807a004c03780630242004403680bb00e200540fd803b005e005c01f807312e221c448b88e1111a25d42ff86910c4e08bc0eb86b3214207b44b4862d12ba0e6405b90a720c242a48298349068a04b41d18edb272e428a8cac19f0e0d25a6195945d10be217438384fb12d13d8e29f8f62a143) (q (ReplayFast.packedGroup 6 0x52b421f9508aa17166c2c055098f62056ca83c72909915256a4a870919b2137c6628503197a1ad465b94db19a217fc34984450df2213c3fb94fd82b61322a6dc6bf088a166c2c094ff0dce0e0c3f294db0e461714a5f53d9836604240ba45818af616042eb93d929f9541634e86bf0b361844a48855b064e0c0ca81c1c503c1540637c87df10b153fe35f859b0dce1ba424f830308d60e0c2bd85810bae53f69cd81c10ab553ee0f583830b0553e61ae8396a9ef05f42365195a32a1432a7ac4d12955534625c85a30dcd46566628ca909be53448ca8cd8a9a3189435694d0a32b32a466283c909be4654343869d0d3e32dc66d8cd1263a17fc9d454d3841a09aaa5cc7b3290146562ac850909621b14373859b19a2331465484df232a336c65b9455293b2004a0494aca32b32a41e484df0bfe1a448ca54858042030a8caccb727524c7266ac21f273521c607a93868ab3331427d8cd5293a21c4662855929a63354a7a94b88ab33354654855919b21abc27c862129a115661e484f919aa18842ac8cbd0d720e1422293a30ffa1fec39487cf0fce219c2078471033a1c1a2acd19510e212e427c94d300fa1b04a328cb707761b9c343869d28aa336c3948559290953d603e86c1096a0e2ca3254f38c221a8c37f54f190de108a2acc5f50bfe33442d6855886ef184c1bb933aa9df1be442787f7274553b64af8860a9d71ca441554af8c2252baa44c371291153a604980baa9cb0f04375487190e23354a38949c90e351c443854bb81ea52ce0a2812090e34654a69887119aa539465e8cc529d2336c4be897b29be52cca608cb710c252ec64f54e992fa25ec17e94df181e52cc34a853510c6127c3ed8cb729cf10f499e54e5a32a534c438897d12f612c4a71d4df0a6953860148398a9bf06dc9ac54dd845616e2a6dc445093e11ac65b87e529b34f4c98e54d78fce1feaa69ccd5232a534ca5c54d590c24f4c9d147878f0e1cbaa69c4df19aa140c6548cc50c421acca68ccb728aa1ca443394cf8e0e0cfc5ce54cd82b6132aa65d3a90995532619b9347290146568ca8ccca98f075c85354c58126030aa61d389021d09ae397878704d5502e2c4930f8c02502a969c6d70da64b4a967d30f259d5226a44911ca983134429954bf8d261be2a5ec86129774f4c88e549d99b21abc662861f0e12336ca4e870710c24ca4a56c323295952e665e94b919894ea69d486f8a9734e8c3948867296552de30386f8a96b085c104883ea96751cc5ce54b182321d0c39054af8d464ceaa06c6c100f612dc377940d0dd552b6a408c90a957185437f53fd81264ff2a54c0930179529e29586eea94b0f3420f54a38d72219443194070fce20e42358585093e1bbaa00c3c7280152862c2838310714c4e0d99312a93f152422987df101d465666a861f19aa1acc277870d2329527619b83231921526e11a9318a91b1f3c3fe471799b22e7438b948d19b54c3e36a930ea9331114a4bc3c7098d52563868ccca927084c9cb54918d3a1ba2a47c2290b7152361938323181e32441999327036605643d8874f02ea042465b548b8792131aa44c453290f1f6c3fd548590b21be2a41c15f281d51de37c83c9109e1fdc98e487190e251c627d8cc4a74303d4090487190e24e82a37c6030a9551ae397878704d9519624a849308920482438cb9d19aa1acc311887119b21c248cad19519b521c65ce833f19aa4da443087230d66188c8ca887119b5503634f85b8a8170dc42a44871996e1b043868693199a12c4375869f10e233429f4c23506254e8665e93a127d14fee06f80c0a7d32e7419f8cd526d232f443093d3274633129dec22f105d4e8e0ad926c8843179421053a189ea33129cfc35d07354df63fd84c8a6bf0c8c1938b071922303c117815b066609e4187868f222d4c8609d9396a32b0c8c6489349160d44761e3931ca14f1a64853477f8c521dfa393c6290e4d3ec602394709d4b011ca37477b86721dea743c333264125de118947690df0124a35485f85164472429ce8712ed212e1e3935e90930cbca06484786724e822acc53d0ab1211635c93fa9087189c9d1439f809e0e7a420c3b126f91c963048724907f14eca32456d8cea15b241cc53b1d4920d61438fb090671b048ca4831806a502a410c61d2779207e025939e8ad714ec2b545498a7215222b3c53b0acd076e01a81da83bb00d40ee41d9806a07621b9c03706e502a601880a88233010c08c40b9808202e20fac04503e907ce02281f28713011c1c44387808e0e1a2b4c53b0ad11dae429876a8e97214c3a547d990a61f62404c85310111d6642f87589027217c40947e390be1f8a3c9c85f0f251ee641987b88ecf20cc3b3476190661d82402c83310411e1641987848fa720cc3e947bf90661efa38fc8450e3d1ef6422881e8f6f21143de41bf8f6e06fa3c8c7b70f211dce3db87728eaf1edc3ab47518f6e1d423f5c8050fd51f7e40287de8f9720143e54755900a1d523a7c8050e9d20be41a93e8904b2124423478b90921e2a3edc8490fb5202e424880a8f6b1ed441247f58f6a1fd23eac7b50fa9208e3da886e8f831ed43e048039006208a3c3c8030f0d1d8e40187628e3b212c38e476590961d92332c8430cc920ae42086648f8720fc3324759907219922eac8310ba91cde41785d48e6b20ac2ea43cb8f86) (ReplayFast.packedGroup 6 0x2dfc70b8c7d088a51bc72c8df9064231f434784a3267951be36182f90dd61bbc343869f0b0a393c0eb946eaa5b54b49ccc6c305f254f49cc425f9092142428685250a4e097caa58d432af62ffaaa5c8012812552cac2d4810e123502aa5c6c90e522164400940905f2553c375954b0d3e560e37c95638bfe520469a425f90921b24394885904be558c19f8bfeaac7558ca96d52d2b031be4303870916f9558e36482f92a9e4e66375954b0d3e558c37c425f8e52219c42c825f2732195c32e86f90b821c1a12fc3410e52219c3fe93a51b86189438386ad1cb220d417c81eb06b22ffc13180b704bd4e66ac093991b295606394886710b24e6431287090e0e37dc32882f90df21bac2ff869f1bd94e6639488590ff61e2c3ed8693087e1be42fa860706424e64ab181090e120a7c22d8b7d039e0d9cabfc69f0ac155f60af830caaf72004a04949aaaf30be434e86eaaaef1abc41e549b8666526aabac28903f955ce1999571846a4cc2ab7c5c7062155b617986eaaad7171c37c556982be0c42ab3d4d502be3424a2a8cf8aacb075c14c55358c0a54d2ab1c5ff0c0e2dc2ab0c15b2abf10fc264555d86e2153aaadc4850845556639186f8aaab0f24314840ea9ab1324265843f079236525e7c31b0d0921262ac8c43109238d40ad8df9179e136a621c849188651b4a6a5537a7be17ca395c72b0ba953562ac8d23065e05940ac94bf86864822a36cc43109215646ed84db0d261adc1908c6504ee5564a36884f262e55149ab8daf0b92187c1e6883d1c5a544421e8dfea8db25a45af47d98fb22182621c5591092136c621815b0e1237dc5e7c43f179e1322621c4db09ae21242ac815b28da310c39484cb099217142e5843f26ae314443087231205310e2ac884909ae136c0ad946d10b2219caa293570b82187c481953718865354a5f546d979e1324a928bf98962553a5e7c33d10021ca43ab886726ae2f3c30b86270c3e0f342128bf92a2202d4a3681aaaa9b09fca8ec15f2a39550e1e695118c5e5442a8cc6a72675536e34f94daa9ab5354a8c54cd8b9e131a9d1c08b005921262ac94cd109238d470b93a30e52219c9ab94ad8c4e2ffa424d4cd09ae14942ac88491bfe5534aaa8c6504ee1a54aac95430d6e555ca5686bf1c59556642a8863120617049ab55578c3e54bc4319356aaab554c17e8e2d0dde187c2c2935710ca501c4ba8bea9093533426b852510921562a7fc69f29fd552e34a869318a154de63c94ed1be5212619e954b02b61c2442495372aa635043ff8e14aaa71afca9e5537aa4e4d94a408d171846111493686952a6d212635b8849088a384c68b861f29912126264872910ce4d5c2e6861f109234eaaa8c62717f9552e19094bf82b65494264872910b2219c9ab85c1120652fc62854cd89ae14942ac8503299a38d46d7954510c621843c587232a9552b6a97883d1c5a14e4a568e26aa97552c6ed554f8d8254f2aa5d54b2a9b1c24719554b8d261b04a9e8c6504ee042437c829b0bfe0b7c71395478d3e1baaa66c4d70a061564a6695471b8555269b29480aa8f056c1e484cb0e52219caa254cd89ae140c29285592a8e195421f95490e5236541e494ccaa93216443393570b821be2aa3c55929fa1fec39488672a8e55143848dc0aa8f1b04a9e86b726ae55142e48c4304ee1a5441e4bcfa6ae55143138bceaa8b18949ab54ad8d3e52b2aa1c43d1bb5550608b84a308d9549e13f9526aa7f18149d4553b8d2a54ec415553d8d420bf4375553b8b861be2a9cc14102414c560af88490992173498a54ed887e1adc13b869b2a6e131c2e585cf29da4d5aa9bc6b70ff61ca441e88670b924d5aa9ac607165954ce9b49531a79625d2a97c53b0d7620f2723c7090e1a391a9dec6292779097605b862904b946ce0be8181236554b634486931bed54ae3ac884eaa5301fc03d84c4aa4f09dc61154eb8ba253aaa92c445087e373aa91c1170d7a4fbaa90c3c9016e18a4205551f84fe0c32a8ed3650619546e0a38126aa2f03841fc46658f221992a8ac21d0401543603b807b0371542e0ac830ca9c70c640b254d182860482a67c61306f9527613c8310a8e310f4229535f85061a12426c84d0865334604a80c2999b023c0564717829e02022acd471199a156438b8cc5293a336c34e86a319b232dc66886ad0a7210fc9af8b9ca93b1c2466c949d19525354a67549d996e1a7c66885ff0d0e51da666d471199a534466d8cc529ea327ca4e8cb6a9a31c2466c94d11989536e35f950aa9a3156466687172a2e32a4a8c8cbd196e1ad431786bf29a210fca6d8cd10bfe538c64f950d093e5452a71c97d12f60f3420f83832a36127ca71551b88d61f9439194beaa331afc25883950dd60c14a325517996e515439488592a2a12c465e86b529b633442ff94beaa2b1afca68897d12f6538ea7186eaaa271d3c0bb5511872a107aa6ac62f0cda199c1ca857b0dc2124aa56c59b0dcd33366668cb70e1a336c27794aca92b1a148cac36106f11c5e8ca949509be1c5c6668503198a533e65e95110d6a5354a6755118c4e2e7238bc70d19b61a7438b550f8d3620f29f0d3e108d91ede3db87d0aa13161437354958ab24654a4a8cdb2a1232daa86c3710c021a5c21e84530fba1f5c40b87e30a9211ac2c283830af5542626f94aca93b527488e54ad998a)))) (q (q (ReplayFast.packedGroup 6 0xe7637281bb06c7182c2dd42db8d4e1582169c421084d0b36023804323810b1e11486ee83eb0eec1ce41cb8bae17941fd41bb8dca16f205cc2812b8100261078035008604c49f9400785b619dc16940058742491c1d283ab248a490c1ae8379000a48c4003924701be42441d2924503ea492405c81bb0a4a00220ddc3a103ea49240029231000e491c1d592430766493c1d2924506ba02e4ae480e307f60d8c23c85328173491c1d2924503ea49240e583a1017211e425f40b9800a48c4003924701be42441d2924503ea4924004d24d001257442084009a49a00149188007248e0eac92180df21220ecc92783a5248a07d492483cd084a15bcae8939e800f001c0029231039600fc92383a507664914927822926e50016aec80051ff607d492481bb08f21204926918501720022042d4070f8500260028ffb0012072c01c80848377002413181f52492072c1d095cf098502e606d95d4810b4dcc115826306b100160048005244a0e84ae692432bb61d1a041c0fb0d09016e0e281e480a3155c2df4005800e0024121800500a2440c042821f245606f40e5805b00be0e840868113005203bc149837923a207641eb80870ebe020a042c03b03960e84040801b0219014600480050486072c0b891d100a248ac0de95cd248645240dd9091010a095405c93732bb102e602d805f045648ec92382972b9607643a080b88377072c1d0804901264fd492383a5248a0d74ae3837d0b5e06ea041c73b015101460e583a1009a087c04095cd229100160028009a49e0ecc9234005800a001eae69242800b01dc12181cb00be0e840048083000a001c04391d1248e0e94922835d06fa15140ed875b0eba1d0c3cf8051058703bc0864051874207d4924835d2b8e017402f910300a2575c0ddc3a103ea49240e58f1f1e42130c23a847f0d0a0c6c07d816a80a307d492481cb00ba0e84149829724761b9418384c30566117c24081192309003616382c30d09002600483a12bb60df2004c0770486016c02f85450aaa57741eb80a90e761cf43af87d503b606ec004800d037a48ac028850f248e572c31e842e80a307d492481cb07423c7c7908051097e461423b82ccabbb0e841bc95db86ba576692283a5248d0b3625f84c50906166c34282cd03fd575e36686e505de48ea028c1f52492072c02e805f074212fc262845f0d9a1b942cd8051247607fc3ce82b305d91d1e2ab837c8397072c92481f58762491a0eec0950179072e02f83a1028e054c0a691852476440c0e58747248e0e941d583b3248a490c927939f072215d42b1922b05720df42a28557244a0a5c0de81dd03ea1d943ad405180ba016402887430e3a04640de82b303fe48aa3a3c1cb248e10461d083a507564914a7c924283970e840e59247074a0eac922924306ba0de20e5d2470e8e0f34ae69243096e051c8c2806700de01ec1d08f1f1e420e941d99245249e11d423f847906ba0e5492695c7082216f4342862d22fa17cc04a81cb005a03ec0ca91d08e8f5734921845f028e46140a6910301d2054c91d805d00be0e8492383a507664914927835d27220df42ba85450aae48ac91282b9037a0a5c08c81dd0ec61d1aaeac19f2121574e04280b8aba312040cf9184ab9f1b941ac55cd8756491aae5c3a107fe3c7c79083a507620ecc9229249249e4e441ae83970ade11e492684052122030c04b80950be657262a8837cab8f15541be55c58116036c05e55c38d0219cc16c559fa7be567aae0c6c305a94fd601f93f480174fcc03087450f8204640058386ab7f0ec428f80d71d2d3afe01980371d7d56f62258684ab771a5c34c868b18a510d60198037006a4452217c42f00b610d2adcc3b11f3956de39788030b2d56d6a338496ab671a0c24b539f876e4e7aad8c82510c54d86199823526c24db4187484783e2211aad7c6f5050e4ce2ad6c14d022556ae0a884bf00f206e2ad4c0a702f5074613d81d1053d539e25094e6ab4f038405955a58286049aad1c0dd0181568631781f90b05567e31785f2ab3302340b1546d8126058a621c0db0165097e191825f1c6a51b426b85251886215c42793a5262e56646ff86b517d6567619f959b8c4e1c1aaccc5030d9236bc5f5862516be0cfc05b822f04c21c240f588351c6556060c89090a733042414d4c439c6a310c9cc8e330d125602aa0c43d2a81565e34994b6aabb1804aae5595878e0f92ac9c10908b556463fb8748ab1f31b471d81d716d1563607e844b004a058aab6c6c32ad9562e07a812290bf217c0fe802302c55626117825cab0f073c15055858a3a0f7aa84c49f2a1155b6350956ca8df073c9ecc3670ac1097e12f832327b21344a37815b10021d44a04832729022c6c6118d0919d6029cac1c10902f155ee03a810ca7b30c8c9ec815b0992132c32d843f0b96532468453d986462004a04875102b60c9ca408d2d1a124f6461153b98c4e4ee2ab3c0a707c9552e31786c5072a15eaa6ac3c10b7d21260eb86990a95097e12f8848a8df51bcab354ad8e1a3792424c4d7109251be281952529f921260ad94d484bf097ca3784d70a4a140c424880128121ca442c954b10ce55ec6a18e17066e1ad4a568706aaf72004a049584aa971b0c17c86eb0d0e1a7cac194811a8554b63868d2ca8df212439488590ff61f6c3fe881709ae149428183212a5a) (q (ReplayFast.packedGroup 6 0x17f46f48d531bca0c9c1918dd51896340c13c815d06221ebc3d894070e52132c26684df0cb611146e484f71b1e18b41e695430c8a107ca508de2ae4f169c32657258f660c42b91d33f0e0d5c860e081fcae3f169c34f8f44ae3b1b1c2c1571b87821312a0ec22728395c6611081e0ae2f120c092400ba82216f2000c04708ca002c00180010e8a0462b8ac04302661cc2a8cc1e12a32078ab89c69f0ab55c462ba8398ae1f1774212570d81c64c12b85c0df29d15c260a881b8ae0f007c1be570583c600ac3a34099813602642f957038056078a3cac62d079a183c2f9449184fe1e54160437389220dca9afc6f526bd5c06307917d2dff037c43756fd8d3a53d2a95c90304ee54aab7dc66d0cea1baab7cc4950d8215b424956f7867e02dc82b56f58e1e3922b79d59d17e95bc6997875710d24d5ab74c59d0ddd533ea6783fa87ef0fdc1fd86130f714bfe143834125fd06a6b7481a8ab9317dcae456ef8a8214f4b76c07d06f95bae06e94a8add31d5443356e785e24e12b72c0e1260b023405652ff85f20b5a868d0d1260a100c97f56e3815a0ff2b70d3f30fe212aa1afc3792d760d7c20f56df80fe01ec25f56dd8c16156a041c0fd01055b6e1ad96b6adb306f40f956d7806e0eac9f956d5877202023e0c7c100c15b4e28781b8ada3008405d56cf87825b323a1c74302315b360a89690ad9700840564491892212a2b64c1530dca0c1ab63c3bf06f95b161dd839aad8718dc21c56c187de02bab5fc1530dca0f0426156bd81c202b2b5dc35d076e0de2b5cc3bd097d5ade1d28386ad6b169c3058646ad671cf409142cb85960b4434256b181da048ab57c0ef2d055ab6009801b01015aae008801901015a8eb51810cad534e2408656a780ea01e426256a5821e5a8e9c19388ad431b0435f839aad3f08ac2dd569d841e00d409d80d71d495a6e155848aad33023c04885f2ad2f11f4b4947f3895a1fcc17756958aae0dea3a3c3bf0e8d583e10c960ead27051cac5569180720384040568f86c20dfa7cec60b2729104e209841b0be502a612180a884a308247ce4247848e171c1284051877e0142b46c52703715a2e0a3847d02455a2602287a58e5e1e9417440f9890e03e4091568781ea4ec2b42c02501795a0e0a6810c872f10641cb534380f24d0a3dfc22b0446156a001c7bf27e6000c1c35681806e0eb49f9567f8a9659f64048814a793024c9e44f7b9e12147c7834f779ef614547bb566b81923a6ab34cead02723ca27cec2b505d1360e2c38d829f1359a47c483ab1f393fd6b358ff51e8159ee09e81351d8d59e604580baacef4fcc36c87a305dd59d60a684c4ace703640658e9aace30ef41be566f828203b4086566d8572301ab35c21104163cd2b34c3b3075e3e02b33c0cf01ae39dab32c3ef06fd598e00c8065015d09ee156827aacc301140208e909e873d0c7ae82071ea13d0e10a820b1e8558b61dc962cacbf597c7948f2f0a223c9ab2fd65f1f2614547cc565f8a3e14647d0565d9d8e147c762565b82da3c42b2ccf2302da3c026cacf2702da3c1a6a5cdb91a960dc46ca5657905e1ebc18856558292044ab29c30d2ca305d4b27c74f0f6159360778110ac971004426427b8a7a150c13d56499eda1b647cf5647a6821e22b22c021015d590e2a38f22ac830354a35563f808e010c771563dac7a1b4c36a8f6aac7b3dc436b8fa2ac770f042dd562f9e563e5428f8f9eac5758acb1756398622174c2665637a90e115aa4fc60106e2527ab1acf232c67148c7c056318a7a15041be562f9e4e1474794480390061cbab16c53f0a8211e41cd562b8a42148c7c956298296044ab13c86126520c32b12c53d0a7e01ac03485b88f0f39ec0b98ec884d31e1c13456239f3a18f47ae56218eca1c8213dc22303c908ce34c8547053107be7c88fa108ca3baa0e9c21b03f906fe11981ef03a609ec0df4fb188063ec2b0fc07d00f616e2b0ec66b0dfd586e4009409061958661e484caa7db0eec9f647338e6612a2b0bc7b708614dd639787a526e958560a384810249584e0a384810772130a9f6c21f27d91ee61ae837c89231ee43f84489891212443425611843a07fab07c1c103c1583614386c705ad582e2c18cd50af558262b082252675581e0a69376ac0b038c1fc560381ba53a2b00c445099d4d6629a81b5036e4d642d895ff8c9a0d5c3775359a6b202042d986eeabfb088c0f455fb8b3a1912afcc6c305ad54fea9f9498abef1bbc25c84bb0c9f5044326c64f0bae1932422c53b108957d60a18122abe70e54aa595ed093a160c9d8821f004e4e6aaf8c117232157be409884eabdb0e543628492abd716747a255e983fa0b527b4c5991ed1579e2598534abcb209c3b455e3905e1f0aabcc6c32af1578640b87fcabbf0d5c37555dd8a920f7caedc7cb101d4cce1c083bf2665576611281e8abaf0efc1c055d58b361bb2ae8c2df093e1baaae7c2810d0957360e78560ab9708c4185532f867a4cbaae4c5870a91571e08a82d6a6471b0c17993849c834c8c7205379a292051c09193b108ee0b2c3af51c18b6602fc040514981ee03e43afc6e10dba1a123adc0270042046cada4741824a1cf607c80f70d091cee04580db0175155601180dd0175109e2eb85e507f10ff61fe85dd07ed0fb61f983ed0be510860a4810c88230df41bc861326f1) (ReplayFast.packedGroup 6 0x60e2c1ec7fb098d60ee22b9487098d60e613c95cb03ae5bc2c1bd253000d60d69a08806ade70a0417882d48e3f1c2435694210e3e1ca443396f2b067166432358318c520f14413582fa806565a98cd7d10ff9388e0af93190f625024394885b1c455f461e497d0aec7115cbe1829a9c471be42e297628da310fc084868d04f2057436884cd0ba6173c88b83108e3f388ca10956087971c7c1e5582d8fb6115abdbc53b2f6d60ae2c48848a7bb187c9ee582984f2609e11a8310a6eb084c9ba46d184f21a343fd88010e521f6c3c5940908ae0a6c18886d10ba220aac12c7f72abd595e29d9656b047037405e5821843609cabdac2892f69607ebbb864ab03b183437f5403a8064cd20efc2db03bd606e1528684b033198c1855817872a1b14317960ab02b13eca5e5813a462468c0c290aeb0234d6c70d580f8b32552ac06c4ff1bf9602e29c9116b0134f4ca66495fa652257abfed7e92ff9601e10c81fcb00b098ca3e5803a67e522ac00c15b267e557a6d4c50109f636a261fc4f7187d5ffe1de84c4afcb0eec24a5701ae0251f29b0c15926c1257ebf2895eaffb183cbcd57fba17a46d40c2924aaff30f341fc57f781325e5a1c0c3bd07010b6e01f803d0ac1077e0ef82daafeb037443757f389c65152969c43f25a55fc61e297b8af4310f4bd057ef823e112407f55778a7655dabf6c67b0cfe1e52bf5c6c928d15fa639d84228913013ca33848901fd4d4e13f869326a55e56bca8310afcf057426657e58ba219841855353887a4d4abf1c6c30d420bcc37657e18c260fe2befc12305ad5f7634f9608afb705c480157d9875a5b82bebc6bf0af55f562789454afa7064486957d18c5220ba9a9c6bd26a55f3e026804f0b055f3603f81fcaf9713e4a2a57c983e22082be3c287063d5f16019803708b55e2e0af978a8ec714ec3b15389a7120442be1c7df0f1d18ce1b886970a720f1c2fd88170f9220bc987863307bd5f062289264af7f576caca57bd88a65eee3ef882aaf7314ec310882eaf6f1884413437580560dd4b0457b5851600b2bd9c5d306215ec60468168aeff0574bbf56398fee4d04b1c57af80420432bd6c75102e95646bbf959102f15eae3a78770af530d9c22d57a7af3e1eb4bd2c4cd0b9e20f2bd1c43f02ba5e7cbbf47638d7220f2007c763001d5e862518456af3f1fec400883d28121744189579d877a0de29dbc3c7276d0fde1fe83b707ed5d6ebad816aae5f10fc0af83c72e5e4c6216dc2db2f3a156abccc0252f315e761df8378af370f341fd5799805205aabcbc08302d55e56330882eaf274b241ee9024af23029c304824caf1f0f141f2573181c602ba9dbd3b72efd46be89491ef02e2405a8c1c609105d423e84d918f033e499a832d065247e460c0cf908ea0cb5cc48d7818d20c95e3686c910b033e4142bc5c43f09f20f24267578989f24472bc3ce591c9e162472a57858b1e395abc1d12f07e347cc0b8901c87d70fac1f885f2af0314ec3ac577f887e5de2bbec6c1092d5dee8fd923d02de4092bbcc3c709995dde07180b2aeeb175c2f283f483bf077c016575fac125d7c1bc53cf804a4f3abb9d69928f15dc603087d508615dbe34f859b29b6156c2af83b706ba184c1bc576da46a44bc0b691f2aed744dc8fd817120495da610e81fca9e3179c2f585f129e15d9e0a381228137026c04683faaecb4b3489b845125855d8e21f84cca7034e049d8849caec30a34ba2831eaebf582403f83bf03c2156abaec5fd04995d6e012844aac131584b0481e0aeb3183c31683cd22fa107c39d87b907f117561e385d5105e50243fe884aaeaf1ca42655755811a02c23ccc23504fe07c415e825b274a1e62ba9c7090e1637daba8cd5b014e2d22ba7c58504c61932395c3c90e560972b2bc2350c46595aba6cd0902ba376aba5c22f28b95d26300853903ae08bc413876926555d1e2c48974a897512c7b141a98c4e140405b81a90e0d5d16011802702c5532e1e394caa6bb189c11a8335105e1ebc3fe935d06255796133822f2bca0932ba1cc49078e30aab3fc5f70b0e59fcb9f574189f6376ab9fc58712e9542e13c950aab9709e4ae556f18d321ebc3d688170f16152c36a829890bf217c100400b8452002a3f9c13f0fe547062d891c0ab3f14fcacf541f8a76507aa18c53b286100061d3800086e70eb41b94003808e000aadfc13d2b7d51a637a946886cb013c1b253ad878e4eb27b4c6131ed151c63499470aa8313fcb78532f89fe4cba3adc06f0eb5532635e9540a62b13ec98a548989f65322969c69729114b3e96992cea81b01f4a06573384fe5cca054c0d1015106fe29c81be873b0f041ce41bb845606ea12fc4df04bd5cf63858e46ae770ef4261484181b22102b8bc1472e2d5c461dd9710ad630504b584051844a0142b64c22b2d915a561df969481730bcc05c48458c422112b9cc60b1ed1568636395a0aba7031cae955358442078aa5ac6b3296917e62fc9534aa8b1404aa2483f8d6620fa41cc6b3107120d63618834ae6f052416141dd81be07723dcc3b70f715cd61de9630a9f30edca7c47e98bb61fa2a3dc1c128f54e461db9390a4a700f4929573384620cc41855731830a062485b572f8f621ca4266572d888a3722a90c4f92a410dde2d48376ae570574265572989ee132aa50c5c50bea171c5a086070c12))) (q (ReplayFast.packedGroup 6 0x13547b48d8f28fa378c5eb82630c3e1e6215fc3270e1e15fc15f8c5105ca1c3c2bf827f168e376cb9987af0f5a4a443e4878b1bda0a643518611039e53d42b08d5906ce156e1e386092acd0afe7af870f0afe0cc4358827f0c1a550c17282bf167e2294454815d061a1eb4a04878b286a20944348299057a61341028b3128924e541a3835106aa161495c923b2b7e1b6a15fc6b10afe3d7caa182e50c1a197c21d83270de60cc4366827f06120accb9987ad28124a443c59435104a21a414c82bf039e0454abb8445309a5de429e86a30ab61584a7a85850b3216a4b5d86db06f2127c014802b05221a14365849509be140c383861f1b255de613f9733252218342bf97a51b965124281826306aa5304c448d54aaef5ccc3d7860d1bae1a8ca7a8d5130fa185c31698651b19550e306832706622b946249733088a5024623886930165124281826306aa5304c448c2a9ebf550c2bf8711064e3d7c62586b104fe0cc49a887110afe2d04b9998390f5a3784abb94f330de378a7afcf5f2a855bc60ae9778aa871ac413f83310e1e15fc1848b472e9a376cbd397329ebf0c9c2bf83310d6209fc30695432892098cb7882e51ebe20f43d69862ade32b94b7898890d4653d4615554384fe0cc4358895f10c20c9c2bf980b3066613459895432e6560ce17286b104fe0cc49a8857f167e5cccc1c87ad1bae20f4abb8f5f1c8e3762c05cc3b309a31227afc3471ebd5e962bf827f166236449489732ade309fc5728c4d30165ccaa8fc39509394a460eb86032de115fe2bf87110e3d310631693ea8aff1a3438483310d6209fc620857f252210fca8f954382ba5e9a948c70f1c6915fe620868d0e121ac413f92912a3e1eb43d887292f4a1ac434687092a3e617c3d694350f5e501c198827f16c615fc5f78503306638c4aa197391aea61ec715551f8662547cb99815d16c5617e13f87ad0f621ca4bd2827f2c4e36ca948cc4106120ca2620c32718824a42c26c62509ee1c1a948c68d0d6209fc94887ad0f621e2c394985f0e1e3194bd2c43f02ba5e92948c3312a3e5ccc0ae870f16bd3106193860d188251241a3835504de09c430693950c5a1a34c3187ad0f621e2c394985f309a1a8c16d85a929ea623cc4885030a6a12cc948589198ae5dfc616584d8c1a0cc4c2684d13121618e1989892b09b18b429b984d2b5a607c9114c41864e18341988c410df61344c4a98930d1a1ac43d787ad0f621f243b7878b0e52617cc4b98632efe30a2c4bcae9187a30bc11880a70c124cac1e2946f07c9625619898910f5a624ac48c68d0d621e2cc2f989098830cc4620989382b2547a620d4f30d1a1ac413f87ad0f16617c6208539107a10fcb138c3c98833184c318c40b1230cc413f9891107a10fc5748c6130f630bac48c5390ba23184b978c32b11f0cc413f843d19961d8c5748c2f18c618acc3e588d8c4a13f4383585f8d1a09fcc2f588984626224b99534f8c4e4d3aa89d5130f61622e03b8075060d62263969790a69f18945e9457f9c060acc5f7934f0a7214ec7158e310c161a9c2cc8f9d0ab618ac99d947b29f215fa042c53b010a25d2bdec53906e25ef2c43c5032a8556261339588b10b05040925883816e140485f5881845e099cbc841df8c161a9c0ef587f846a029c133830b0e5a5d72c3ed73304621ebc3b7979104c6192ac3dd733046251143d7584d879a6132c27d3412a155d1ec278d28a69f08d413f86b10d1a10f49a7567dae8e59f4a0558798c5a5c02c3bc2632b11391e3158e4695a708d45695825ab2e056cc12884eaf431a34bd056f580ea09ca38ac7152de961d60a781b88b034cecb5d85808ccb14ec33258738212614ac38c1f10f5a50d415e586f9ed21352c36c8630e0d61ae11f802702c1618e198827f09ee618aa6bc1090eb2535ac34c33d1915532627f94c8a99b2154427883d0fee5332af7d5ef12e960ce358983286274d1c189583383e225d436a82bc9f373e6c4ba4847845e211a723c60b30651c5636687151c8d3d7e1a88f5eb06308d4c1858678e1234c2a6bc78905354fbe08b84f502b64fbca6b84c8b0cb08c48c1c3c52305618e21f86250e0e257c430585f85ca4e62a05c68d28154f6627d93d8a81f087c10053d9865e09fc21f815f27b2133c2e985cf222e4cc29ecc32f04fe057cbcf471f8e3e0c8c9ec84fb281e1ab49ec95610e52219cc2f58618dae0a6c1508661048b0904122882eb0bf56745d6585d89f61322c2ac6030e6d503e9ec815d30aa10fc35686d115d608c4a0744a3894613d490d585b829206e2a07c33709f652242e5940eaf2b08c42fe9794b00f0704c035859a8465172c2bc279053d6156193871eb0a7075c4249851a00e0a7a9ecc70f27b1613e58a935b19c9613631697fd0f720fd2b13c62502b20cdc28096270e0d591e13c823103ae0c44b23829eb0970cdcae55445902e1dbc987974f2f214f6638f93d9064634729ecc71f1c3e18341938c5f02124f643468b5904f208c430181d7053e1e3440b876f0a9660aca2e85851c3a098ca225849814e6122a7bc4ff29ed61260ac93372c9f593c0bc53d98e3e0c9c1918d1d1c3e386c62f860d0d4604245f382790d1a0cd499387ad0fb61e2c14d829f0dae073c9ec845cb08f02640b04bf18eb22fc2c22c4fb297a5672c21c7293083219cace583f8c06) (q (ReplayFast.packedGroup 6 0x13ecc0093569b0f1a943508ce91b8216fc3338dfb1cb2337421f861b0d6e300419d8d871b1613ec9ab886510c64e94a0387e72e7e395c31798871c322e0408b882129f611c26c3cc01308a37ea2dfc6a10d4a38546c38dfb064235142df956b1cad16fe3508d870d4a37041908d451c2a16fc6008e190d6a13cc19a870710c24ca49e98e869b0f1c2c6c345bf8c5e1a9c350866d0cce140caf68395095e56842df4d879c2a361c35095549c2b1a8430d95509b0f33a42ff8dc10d421a1caa1870b2ab2361c7298e1509e64ea4bd34e53b10e394cab5c6b309f6057c19b97232abd556635086872a7e3854c0a9558aa7f13cca9f55599b8233a4350866d0a0613ec19b92d30e0e127c35995ed1ca5550e35097529b831a843528dc12ea637ea6e0cce90d0e550c2ff94990d421c2c6e055438d421a9472c8dc5291a0f2467485f70a721a84352978b0ffa550c600555586423502a90c5ff0d0e2172a4cd3a92f9552361908d4499ef33dcbc4540389ea526276dc33310b934ee11a8c0099d31a8469d86a719d238a2749d3290e4655ac1874d3fab2e0564a014d3d9db6565a674c6a70d4234ec6f78ce909f660945b94d3b8e1233a22dfc5830af6582c0fb85be9a6718bcaf94d2b8ffa1f3caaa4d21808e01149ee4d15806600dc22e4d078c1e2ca267bd48d2a4133a635286a7064234e46f881591c5613ecaaf880128124cdc5ba4c8f8e1e393a610c4f32e4649b25d8d8871cad2c662c685871ca126c669c92d319dd26bec548d3f316e62a469f8d211a0e26c468a89af1a6662a469f86930e1234f42d398c12e3e3e746478cf7067a61f4aac8860936326bc6998ce9315234fcc5187091a7a1b04a3049afb15234fc69d89af315234fc2ff8d070d262c6437c49afb15234fc3868d2b135e26c426f84ff26b212c468a4b199632323c35b8bb0963362a469f870d1a5617fc6748d070d2626bc4d882f90d86629c29295f72a7a16146108e9310922c62c53d8a91a7e1c3469585ff135e26c49ac98a91a7e1c346958d070d2612c468a86b50df22ec65d891c1909e4c5cace4ce9b15234fc6748d3b8e1234f2674d8a91a7e33a4690c70d1a5533a6c548d3f316e63046908c2105fa26bc4d895f70b0a169c6998d3b315234fc683860f19d22c649878e8f2b2d34eec548d3f1a0e1a4c7498d07315234fc3498549261e0d9c67483fd07ea17941e898389a4362a469f89af1362629cc5f8d3b3182240c427931723822ec426f8d210d5656728e0c53326b206d40db84b92382193a690d8bf1a76137c69058c1b15234fc3038b189a43341c0848293315234fc690816502b6557c87b87292b5a2164a3089030bfe34cac5fd8a90e1634fac53d8a91a7e629cc5bc70b1a75629e683860f0c1633a4c538d32b15362fc1938c21316e34f434e98a90dfd62dec5b8d3b317e53cc69986cd0b1e16d4690816502b6487ac5bd8bf064e3084a798d33316e341c30686ff0d3a2c6469e81d70c064d6c674985f013e2ec4356822f31765672120c24107c962a6c5f94f31a66341c30a98a8b17f341cc5f8d2b1a4262d4400875102b606cc0ba8109064e3082ac2d11d0ffa1f241e383710c02561496958bf89a233a4c5f8d209007200c2ca58bf82b6341c1938c2116320424c5ec0a72b2162ee432876f049d62e688e95e12ab962de27d8d20b16b139cab058b3883e62c61dc839ab15f182c2d38644b15b182405393acb1570be436186eab1532c649ad8ce8b14f4d6c58c5637afe6042421f9636b14b075c14f40ab8156039ac51c4b11a7a629467484d1314562962588d3d1a0e348435698451761628e3848d3eb143071c9cd52dba5b61ee496b589f824e0484360873cb13b1834c4dc69d0dfd62660a49376b12f0a3c18f5895816202ccbaa97772b4e008403a810f2ed9624e01280232ebd624698783712f7d4d1605386092689586606c901ca9171114278948a89c705742719618b11f183c325588d878e20bac44d3c52c1e15f2c15c60330550dd63098374aec308ecbb0475b80ce1d6ac3ec6b53119557634b955ca7bb1acc9ee57f98c1e5fe2987c697261d2126301884883770f040dd552b8d2a54aab44c0352d1157761e395dca7ab180c42481d727a961ee3078646a1b7436c933587184fe61c4a13586f8c7a5e422e1c43f299a1be42e185c5107a1fec98e58658f124d04c31585f87f60ff40e583cf2d8e4faac1cd4790c954d4e1979352b0671fec400883d28121744188580b84c65e42c01c6a529e95e9e0ae955e85b7184416d455d8b321572bd2c72d26555de63d68310a84f09fca13551f8d8a547aba1cddb09ca3792b98c029021956fe1ae837aaaef18b421155678c4a460aa9bc62d2a6d0b0602280430581550e3138235105d52f6a37932aa62708c42fe882e83b70564989400f801e076a9dad4bd0e0d4a46c2684f730050e76115839c9ebf310cb9883d508492096281852c8f334cb49d946b189fe380a2bfd2050dae47e215fc2bf0afe1ac43848b4b2e661ec43948ddf02ba13eca4485cb09951b2e3069448857f1c3c388857f064e0afc34386530d161a3c36586fd189653d46288ae518565d0cc3e82312e66182430b93b48d9753cc37f860d18e50afe38787110afe0afc6f2857f0e220c9c15f8c4b05ca0cc43588dd516825284b9998392812378443494f3309a) (ReplayFast.packedGroup 6 0x63760c3818122ed5f5e2ce97d6aab3181caac58db8096013c24e58d983d620d2c52c1093149635e27f85011b454e0633b9380b1ab2fe43848b7cb1930dc4c6442898d920a2434258d38e222df29f4c3372b3a4cb49f441a9867e06a2a9cc0ed2a715b5602796d4b1a30cf419f8b9eb0e30d4c16b5513814e544c99a543f842659029b6c213287d39669b681a69c670b7cc654df784f255f26a0c8612652218c3c588650ede205c301823104f21a640eb88492766092414c948d053e153c1d7821511ed2df65be8d4130e238cc6fb843f09f652e42644b7d9bee38cc27d8b7d304a0c8c72c58cf878e132ac66c3cd084536de3118db6aadf55bc48158cb887e1a6ca6b58c98212452ac62d88b06b162fe0bf90beb1731c345b5587182b638caa87c27902124eeeb2783109c47388c4324e2184f21a547384de78d724eea5b5cb6b1c4134be0fc971c97e71aecc384b6b9bce2fcc3948b6b1a5e057c27d955ea93b10fca8743e782ba52721f0c3e70b8a0f82c2ac53f0a7a16eab9ec85724df205c4244e438a7208c4c2a4bf397e6219c3d88b6b1a5e189c19a8e2124de390c9f4526f8cba50da725c6b509fe1c1a721cb6b02ba34ba705c3c90e6d36de196942703e249bc12d4c6f844a078a5b5cb6b109e4c5c6374b6b8646392cc5f8b6a98df2fccc5c8c6f1c8663149b44c6f97e6189cc648e0b0646392cb9e8b6b045e181c1908c6f317238844818857102e632c6db954b301e16144248e3cb197613432c97d0b19362e435a870709e63882c63c28d04760c7ac62c4fb1c41630e811816f247563063fb9317099613242e5865b0e0d4eee31093bab17f565c6f3572987925ca2c5cc33f17e543f687e90ff04aa4142c5bc69b314f042414f58a38c0a240ac1cc08d00594d1e331865b066a4d1c9f44779866e1de2c0ac105007a00ec15857bf99b60afc6a157a786422edaab4c15f2ad2198c26441ab899e20043ab81aaac1718acb054d2b816e5f2c27c8d2aaf170eec1cc45938a72164abc4c1592e470ccc11a830e928308bc0ac8940acfb0cac16a41c3838608faa05c159062133a61908164811f179c307808f30711a8611786a0951f17c41fa46a7a13614a486746a58fa621b22dfc5891071041608284fb2cfa041426f85bf0d4a19b4353870915062a1c27f85011c0655446d946a7ae4604142df8ce90d4e1a9419084df0e121c3c7188d271c6a14046d997591aea502c5b18a8f100d59f6b91810509be16fc67486a70d4a19b433387090e1e33245f78e3509fe14047018db31a665d64718967d1ae95d4e30080a731215c8e2df87090d4a041427d8ddeabe7340c15f8cb0ab4313ec27f8dc6aa8718b420f548d849e03441244a2f894e1c7a082c5bf0d4a0414a46870f145e0c846a14a2f8b7e523408295430d5a1a941908a2f19fa349c21f8bb719df0cfc9484a2f8b7e33a43528a2f19de349caaad11d25a61ff43698e23902e4c3a3aad3572b3a2e822c9c6032779164631593ea871f0e3c20f43df8c4a189c5d241058b7e1c2419b95a10b7e550c3568ce90d4a0564af9870f0e0e173418787af0f5a1ec440b87c90fb61d54082930f2aaa2f1c517934e820b16fc35687070c4a185c2e585c10e1e388caa18ce90d4a1a1c2c285910b261b4c082955527d62f1a082c37107ca0f7c22e8d1501a605cc08281a700863a5aaf9d5a110c24ca499b86a515b556862df86ad2ad7189c11a83350e0e21849948bfcaaab16fc35686a52b3a2ffaaa1c5bf0e120c842df86ad0d4a34345a593490c4e2f7aa8ec70f1bf1523638485bea633186c3138bda9c471c442df4d3ba5d2062c8694cd98a124ba259cc1b302f52506199830e90bb139cac246a1ab2e511442b45bfaaaa21742df86a1128228bc59c86a117a208bc6cb8d3b0d0e33641908cfb1c4636c2517c60f0d4e19ac334862d0f2a51f413894f10f725dccbfc4941945e18943bc8ce91a7617fc29c86a10d0e1974190948d09ee4c64a8e894112ee2b62a8ec4f728aa1ff4aa18940a63354746854a2f945e1a845f6833506423492517cce91a7617fc29c86a10d0e13dc1908941066a51dc5ee49419a162c745da97cb045e4c6242ecce91a7617fc350868710ba0c846858941169121766748d3b0bfe1a1c42e8a2eaabb136c2965521973e0cc45da485d8f92205c6748d3b0bfe16fc343885d06e25574a908241288954863508ad9067e55ac67495211a7555ae1908b1c8483174c120485d99d234ec3508687064233b42ff833710ba2f12aacc22f263d5556430872319d234ec2ff86870df15546a8f83952a22568408f93dea91b52345f65543846a5f42a46c85d1a4934ee35086a5180234ec19a948ca9f7108cb7f947ca7531adc3834d3b8d4a1a84a4686a50d4234ec6008dfb1c6e056427d955f10021ca4a04886726623a1e32e959c9ca716ec3264e15887e0dc422d4803878e10fc30083710a7262e488e92d30ffa1fec40b87c9105e1f6c98783e507be187c22d82110766034c09c88029b830dc4bdf955c9a771a84352948d0d4a1a8469d4bfd82b20c3a2dfc6a117fa1a942df8e368ec31d843d14d8784fe445c9d94bfd8e161a845fe955519d217fc3438eda99b30cfc5e845bf8d4216fcb9e85bf0d421a9472c87131c9516fe3508d872ea6361c35085bf1b821c2c66c4dc19b0e1c2c3508bfd0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b20ddcf8509aa1d840dd87431d7a19cc2f085e90cfe17643358e731e8e5e2c79d8b6b0b6616c4325960532261264375804b26f53d1e2f085d90c893cee7c287431d7a3dccb1a4e738e863af42f485d928fa3104c7082292c0a39cc5b5985527ca58d2739c03b0bb207b49bd991e8ec33e140dd87610bc217a429f85410a0a135462097f92d8a5fa20ddd70f0e863af40dd990d31c906eeb1987431d7a14f429f962529ba3e0c1e081bb0b72523c7b294e5040608947aa8f471e7606f4c8d8e9904aa39cc0f9c131057207cc17687678ece1e8ac8dc7431d7a646c0ad8f00a9bb1d0c75e86730a7a14fc335849f0dd653741dd99252a7a4d2ac92c49f0ec219cc33f84990a0d58ce7c284d7324a58cc79187431d7a0c9cb2a59258e863af4339866b1baa643438f8b6b0dd60c9cad6561d8bb258723b0c7611f095966024991aa7930c9c26b47618ec23c8c3a18f731d793e0606e81b89ee717a42ec842109aa00841fc9517015939ceb378ee08ec33e1c3b081831e0128be2548a2f09551d863a18ebd007606240c68ee11d32012c9e447438e861d84c9383590e86538cb2c47438e86649c7aa87611eca19cc2f085d90cd63e047c24743b25239cc0709925324e3d543b08f65026e19cc34083491ee654340dc93d7028605447a382d51dc23e0c12982b504a203a45ca8b990f3a12843a1592982e63c8c1a48761324e05c478081731e4664a4c958f471eaa3d9433986811ee60b5412982b517321c345d0992d86460592c95d50d27ad64a67c281731e46649c7aa87611eca19cc2f085d90cd63e062958f811f061bac325863d0dae2df2c93d9271ce605cc1aa8f22b24f0d54b869658b24b1d847b2853d0a860a4c14b81e71e7560e62a18541007260e2c75c53d0a8631ba3b0c033324a3d1c022992706a23d5410383531e4604d4c9482551d321cec3b0835331d51d861a88f55324a3d1c0198045324e081c1a98f23026a3e043b0992904aa3a6431e87310fa253141ff9633086d64a67c0863d0ec209aac93cf8101b203340698f551d326484739476187421d82c92c21d27ad1d8629e853f1f020ec47c48f830dca5a7a0ecc2eb0ec20762c91c08b018a02eac90c08b28f107ce10482b903e538f671e8b7d0e2238ea71ec70f0e2638f2647d7b5191e3942a72c6730cd653943744ed38b12161c5be4e859da605f40bf8e84b23f19cc33586e90dd6053427858e98ce614f429f866b31d21ba2c8ec53f0a86086c0ff4ed39da60644746591b8076150c2a0809301de00b2c8cd341214d645e13f9915846239c2c89c14d2d5a5a0ac88c53d0a8219aca7a837eab7356e41da83b31f2556e6adc8fa2ac2314fc2a19610b21f39cc73c84511cbd643615596289e333c647994ef99d6a3c6c0b68ef8b21708ac339853d0a7e19aca6e80e531f164263b9824eb06b2124c1a95cab20f038cc82d6ab0159640e1e0942e9d5b3ab4a29c17302de3aaaa17c22930a93bc62f085d9285d3b3e7678e89030a3bc2756d4531d5964061e09854b1ff086c9eb58fd80f201dcc2a58fb843e07f2c7cc5e10bb2192a79acf350a8e3d1ab21c6730d0209bc9eb834705a9570e2f085d92849074e29f854303a6570a78cd6431e3163de1fc84dab1eb14f429f98f380f201dc2dc578b8a7e1504bc558f18a7a150ca9a545984f21a6411881d728ba516414c58ef9e7a151c7c258ed8bd214f42ec854107f60dfac75cf231ce605bc78058e98dd60f04a4758e7ac7a2df29e4c0f527915396339853d0a7e19ac2da821f29ca16e2c72c6730cd61ba2c71c62f072a5c72c6ed8dd0a46148498158dda4ca147492f57b58e121c2c5be551daa3a37ea38ac7152e1f2daca7bc71316f91c563888714a9571c4438f87091bd1522e38f8b6aa67304245c8525da2864b8c22892d48ed71dac3bb474b8e9605d24dcc02b03f20e624d6c5d72e1d2676388871f14451ae62c987fc86bf0efc1af44f9af6a4ce2278c5b10b6602020b5c049009e05ac27889bf09f2264ca27870f137113e64d1925d2956269c0b586b9135a53d427c899c935b199c33698da933b26340b5801b0032598c0b4815b1126029c7f946b98d7213c692e94ab134e05ac027801f009201ac24f84b12dfa0b4c4cc899d131a0de44c984f11346447496987fd135a501ca5785850b3621144d744f189e2268a92ed4ab134e271492e84b10e1226fa980d30721a6100c980525d938a1c244df8049009e05ac169899313462674a4587fb0fb6111427889c5009a127c4cc869308ae49741c289af1ec653da92ed4ab134e05ac027801b00324c04295925d02d205b490854f78e1626e2a55c16b0092013c169849f13261c344e2832729ed05aea55816b137152aec6e89ad2956264cc70898d09be127c4cc92d313456386316804f00926332c6ed4ab1326007c03598dd02d626e42d38a4b18820de20b5c16b0e26269ac6fc59b135d63764df816b0e22269aa7bc9991346247c34d9636a9570ffc0b58508a37f1a74a5546b980ce01ac261416b8a521494033806b093e05ac4c98503133a268c22286b9135e18bcbe786bf098505ae29291bf0a52013c00d80190092127ca7b86a702fa05ac84354f7830a496c201925ea37f013c024804b237e470c201906e8d731ae426f801b00320124025816b1346231430f98dd0e0e308443187e729ed) (ReplayFast.packedGroup 6 0x2d6339866b1dcd022e0dd8ebd0a7a1504b32808a813b14f42a18f432a6a3fd2045c08b1ce6082c05a86ed013a0844045820327ad08461088f431db205f477b81852e163a42108c5111d6205cc73440b581161bb404e827b02963fd41619611058a367413d8ff52c220b141088ed702fa3bd2045c6ed03763af404e853d0a82022c05a9665029639e4161816f1e1102d604581bb1d7a14f42a08ec706fe0fbc7c68e78811702740d6962b037614f42a080b503763af404e808b1d7a56e43768e7313f610c473a809d027a0b7c7918f651d023b3403087d502de3aac760969b1e053aae755814b2d863c1a755c3ff1d8a3aac21c84030c763a0c9fe8eb49d9b39d404e813d05be3a0403087d51d993c8e75e81bb2b721bb473989fb1cea027409e853d0a8200cc03087d51f1a5994766d6c31ced10c673a809d027a0b7c0dd853d0a8258c41bf807d07de599c74080610faa10c473b816f02e63c1a740c033006a00c47c58e5e9ceb3d24288963e811703147b9966701165b02739ce751ce63a0273ac1bb1e463af2376c1bb1d7a14f42a08f5d1d9a1bb4b328e808ddb06ec75e8f5d1d9a19cc33586ed013a3e0cadc853d0a820dfc3dc83d707de39d473c8e771cde011c36c851f01ae3dc4b378e5f00663e427b8ce75008e39e4339867f093239842328a592dc13d767ae8215042e08447a998f11e6d3d767b88213041e3d74c788f409d9b3dec739c09d037605cc0b78ecd1ce63c527bdcf7b013a3e0cadc8f8d013a033c01881bb0a7a05bc3dc853d0a8258c41bf807d07ae3c1c7c880472c7e59bc7604f9180c21f54b614f079d8a0b0c7834f8d82e602727bdc09d1ef605ccb2e49fb93f606ea7bdc09d037658c403e82c302de3dea7c5ce6704f639ba7c3c0d701aa3dccc908f569dc33c340b68ec89d7b3af477081ba9f0b1a64c2947ef876210c43f784a89e93011c0228f4888c311847c74f83827a3dae09d8f6a9ee7035cb354f559bc616246f04eef8e3e312a6cecf1502fa3bba05ac3d706fd027604e81bb1b3a02d2754cf330ce6178429e85d90a8619ac0f198f104463c6c3238f1d0dd2369631c86d516f936760dd8ea903763674b9a86730bc217a433f853d0bb264442938ee128c619143dc8493083e36926ced7350a7a15047aa96c71b393d5606e967931d93c0631b96229d7b17642f0864528c63e547d48f551f3d3a9e3858cce9d3b14745b54e9b892e36e60a181b89b4b14f429f8c8f2f6a4dbc7d08fab0da63b4c72b4d9d9d4e17642f0864528c63a747aa8e9a8e871b4c5be458b87fe13b46d44511858a5842230cf9f08ca3ba20f7c43d08b5079632585b4813b06ec04e80b5ae6a36e204ec58b016a06ec2f085e903ca63b4b9a89fb08463af404e96312cde4f94287852703de1d0c6ce409d837602d4c7689fb0a223af42f485e1084600fc339867f0d0219e43358da508c2149c780809d00d658c2230c1bb2e6a3dcc0b88e791cee118473f4f7383765cd47628ecb1d8e118620184609e0363b475e81430ce61a04a86812706a60d249eb82d49d7b27ecb9a86730cfe124c2938ea89b4b39d40b88ec093f714f43dc4511837663b478380b51e06100c4fd963088c311842888d9c93f73c0c2f481bb0bc2108cb9a8f090ce619fc03c807d2da65a342498f1108c236720f2c0b5037617842f4853f01c207949c8939f084a140cb7781b883cb06ec6d2858b037614f42a096652e6a14f42a096c71d7a27ec7808f9f074a03341eb80410a7a150c7d48f731f06079479e8035042258c4b2a93e51d92143c09c97709ee73af42f485e1016a108c7b98f8380fe58c27b9cf0d02b63ea429e853f0a8636ac6d685890aca36c47a797e303fd3d960dd8f238a7a1504b324ebd8a7a150475e837f1e030fbc7ca4ee78dd6368a771c3551ead3af629f83ff2722100c6d2c9fb07de3e3a6d1c5e10a7a176429f85b5285e192a4fdc53d0a820dfa2c5c58b13f63af26cfc19f1dd127ee05a81bb0bc217a429f8425272227ec3a1c7431f32100c7c849fb83765cd429f93910cfe19cc2498ee503de00fc6ce89fb0ce617842ec866b0e261c446d18da50c8a1baca0d990a9b3b06ecb9a8d9d3222367a0f7c1ef1dce11842318ee29dcf3e342348ee69dcb050cac54d9f8bc214f42ec853f1b3e36846d385ff0d221be442b88170a9216142c385890c8a518c5be4ebd8b1602d40dd86730bc217a433f853f1e5e10947939391080a3c94b9a8f292cbe124c23085351b3936f602580f53071162e75e81bb0a7a36f43dc8f010b163aa69f296308b1717a42f080b50846010429e85d90a82149c294963106fe5b1c03583a131da0f5c322983901ea3aa47778ee31dca3b9c01981390c6e100c066858a9e0317a42f080b5084619cc33f81152e6a12642864dbd83765cd46de4ee18a7a1504b634dbd837636e677096308b1714f429f8db91b7a162c4264ee1877e3ccc7948f270ce617842ec866b1ec93af60dd8e7381de58c403e810c8e8710142048f8a83773e143a18ebd2cde3dcc78081bb1ce63c8c2938f87032a3b827b9ce731e461d0cb9b8ebc9ecb1b9c3228f558da618dc5be4f478096013c24c4f3b80924e8a74cc0e1037139ce3a18ebd2cde3b843a18ebd02fa061478096591d3106ee0dd96330e863af40ad8f012d5e3e0c3a18ebd0dae5a6c7b24761af5e)) (q (ReplayFast.packedGroup 6 0x18e1ed824e802f018c0098011002e077a039c62b2fad01be0178577005e1bdc51a80bf0c1e2732017c283005e041c03786f7017e183c01f8a4b0d263b54470897112ae1a84446406f8e1a00bc1418107007e292c037806d002a01c4039855d0b2a1b0c17c855f117a23fc49e8a4d12d2213c9a08a5313560a1c41a87b503fa12c4b74455f820e00fc525855d0b2a1a4c2b1855f06e20be436186f7017e17d43498ef710fe1be44148855109e16143ed93411e8a1bbc337849f096251c43da8a5313351ed6037801306825f7a2cac971111a3bdc48b45639dba3bdc76f455f937a236a2aec1070dee02fc30785f5007e292c34989dd103223ac491822f03ae565c42b88170ede152cba7824886d31a4ca4c41078d2600e401f81070aa21c244a4836913d65fe45068a7b09ee2344303947686d32434313860506d22ac429d88d1045e565c42b882f078e29ea1b4c27d154e3bdc468427d8c161572083c70912fd00be503884f268221543c588570ede205c4838627050625ec43b8693005e00540388551128a294c4da88cb0c0e08bc2af853903ae2124992945d105e093ca46821506de0da404497b50d9a20d40fe85630b2a20743da8061020e0a7c0e8827d0e39157e141897b0aa225142af89e52f69157e503884f2682241c141897b14a626d44658ef715425ed400a803d007e01c441a81fd0d3e166c2af4a53866a4c9a503d597119526f635088848abb00f401f855c9033183c44b428385061bdc037806d007e01c40398709103229d44978a7b149602fca19860f13aa3bdc45948198e120a0c35b86f7103209dc46d8945129202fc30798451245206621f870905061adc34986f7007e206446d89451292189c52580bf127a17d43078539124622141e3822f2bc5206621f87090d2620644b488d111961a4c37b80bf0bea1be240cc071002a0acc9cd86b710aa5334a978e7309ee13cc4de8819141a296cc0b8ab0937b00545038a53302e2aba40cc03f14963d8c54e42838d260a0c40c86071d560c8438489bc9033234415f832111210a0e35b82b30d26203413a82831e4621fc44888b3103208d421f93511ce13c8e038801505664e6c34986070df23aac42a89a1136a10fc7b1952f135d3c2613b8e729e0f04244914ef786e23a3a77ac10912893bb634f855e93cb2a844f2869f1d613b9e34d860330e53b8e0828ed785fa1ba2766c43f25213b1e46b82db11793af611898350c72517275ac6392f213ac601e803f0c261582227c69b0d6e09dc3ac844f053d3aae19899169d1f25a474793249c8718249fc4a998e52390a549ca990e161c345494a9995321c4c55e4e95807e2aac5258abc9d231adc6c34e81814e04247e84e79808652c2119c233264939de1ca85ba9ceb182c2b04e738a72504a737d107200205c48ec4e6da7fe174cab44e698c0a532a730c1990322464272dd09d032a417a52ad1d12b024612275c4eb2be11326b0d84c8948f4424bed91da93ff4954be0910893cf0574b2349df86e2029c80c49b9a3b2114487449b793560b6c4e149098c0e6452466c539104e1da4a2e48438d2e527a324c399093916e6c2c88488aef1c2451c42db8d460b6a2a8c28105e260521dbc4b12af10b3627f8a46838f13ec28089fe812f011402082cd234241c404b85771fc20edc307861324a615e48cd91cb0836071c8d3441b81be60821dbc097059a0edc305841b238a01148d08097076e182c929919b0aee3f841ee889913be090c2a391a70c86472a1dbd1c5076e472c72d85b8876f0edc2bb8fe1012e010483880452342087c2a88553237a466c1ee88990486469c06f82728b7315dc7f088cd014e279a1dbc5771fc201148d082cd24a615e48cd91cb1cb62a8c4f38547076e56fc8de4579843e0eec2ba85b88aef010439d9070876f0edc8e283dd2379106e8de8413876e56fa04bc04120e2106c06d8fe101be469c03b804523420b3404b820128f615dc2ba919b239619240e3c2431cb6233204bc04120e2106c03b8079008a46841668eed1dd6025c02090710836037c02291a1082601dc16685e7038e07f42ba91cb0c92396c484834119a226dc1ca88430d6a2952209c41b00ee01148d082cd0826071c730857903f9104e0209071083601dc03c804523420b347768eeb012f104c4dc81fd24b2025c0614e61808241c420d80df234e036c7f08077008a468416685e7038e07f42ba91cb0c92396cb7388cd2c1e090c8cd441b808241c402291a1059a3bb47758e61083621ba733c07f071a07f2730c0bd004a008c04a809724b25f341cc4e5b8c6e47124fdc0cd2dad1bb6ad681052d51021635d8084886310c497a840325e510c6204840525dd09ee218835504f60314b3c96731d2a03347ab443184223c9c13d8211019a648c74643878072150c2a08f3a84f709ec06982111e4e034477142c5832a3c3213dce6104f60b141c3819f1cb50e1e10896031cc90b160ca8e6284f709ec1088e651cfe39dc06c8e6d31fe39a41c382c50a4e39ea1c3ce5f1cc2022c1b386810cd6053c0a898f11cde074cc878e6705620a5cb3642c58422399406281b884f7398473b80cd1cb65964731827b032a39fa13dc2111cca031473d81492d1908467c3966684170d6c1c341bb8ce617842ec866b0c721b5432386e916f9022e0dd9735037614f42a096c70115) (q (ReplayFast.packedGroup 6 0x590a144c543051125c631393468ef318943bc49638d2e38524abc601312125363008dc0929313d4a914945865a2fca475c69b11d5082e1d1820a83bf0ee40ef493d81be02ea102c2052db124de3058d06925f0a2cbf7492b820a4d7a354c1050d51025e0218096924f1a5ca2249238d2e5ef248dc5fd2bc9245e10696888eff1acc3bf49138c1e617a486c44527dd241e1e697fc91ff177ca784411ac62104247ec6c51a6523e634c93d491e70cfcc4148eb84f24e62473c69b2731238634c9646800304cc00048db80220f04114943a91af0abcb0748d18ba6174421f949d3079233634d94e691971c2c54d48bd87ba3fc245cc17f20dd22ce3878b6a914f062c0ce918a913f400c92f889787ba4952448c01d00d2078413e488d82125bda442c18b030e41c243fd11d2bc24c3a43bcc4128fa183c1e6862d0a8214fc04596c506ce108cbfc96052cf110560088c4128fa08a431683cd22fa107cb8080df07764dcc335867f0ce6615425b9197092d0ac620e84150be5051608282b081f311f4a8d400d828a03e40068121024e123c39e4851a7f620de20e96fe905304dc14b82e89043083412996d88e4300c4063872085f70becae0476b845e099c410876b2f212076304815d04624eda40cc6c90a12124a2dec07900ee16f238bc0110cea1b9cb7d822b0e2d203600881b528211ed6003957505ad1cd61a886ee8ddb1ab43598e2e8d431a243498ddc8c7f1a2434a88508b2b4b6485e840325bd15de8a29057033e43822b1c14d0dd9157e12b82552529154685890ad04a642f222ec81126821dcc1888171049d115606580d11f7510c6099813125990f6e34e85850b0e1b9c35f98a887b3117432a845485b70044040941d04521ba213ec60b0b4e5c4a0efc4812c2a00a41cd4107a5be40c41ee92d4817f183c038c62b0b3e1912037cfd5030a3eb2036c2672e9500fe0c5819d230100f6ae581d7323100ee0b9816d1fcd00e611a8db6802f1a64ab240158862431486384012185004e306864a8023005c008801513e2290400983c71505004e00b801111ae005c008801513e200ec1b8860100262af401c89130c4e08bc41787350f5e202c992894d0aa20c844c29733138500ee00b801300223a54541801700222b0c356801513e2611448940398a7214ec555827d156d005600b801100262af44898039007e183cbfc80bf14262b0c3568a41150610fc67740118026005c01c803f020e004400a803b064e22147638897114e1a6408497f91166227c21f97cb0ff620043ed940908ae127c037899d11a255e4191888d284e224201dc011119500560088107002e3b1c30085390c4e0c8c44882350baa22ca008c107045e0b6c00b8039007e0f640088aa113ba28acbfc8a6b140610fc1e484f703be0cd4a414011820e0f641178627007200fc29c8603002228d44e683272ff224ac50d89f707921cd4466880b04c621242c2864c8023041c1ec869700220c9c4a28ef514ea279c19189b480231a5c01c803f064e0044bfc8f0712460c8c4c589e713a9004619386970022249c08489fd0646279c4c8401187b62674008878d0ffa5f2c1938697125e075c084829f064609e44d04011802201b405e83270c0614e4117803b002a00f403888170ede5f444978a7b03ae0424424869d20a651742c282551e8a4e6c88643db8c0614e411783db2fa2157ca2b89d48abf13444ea43db8f1a1ff41ed84d12f9627521edc3270d2e515c78389230646075c14f827913150f663048107045e189c16d86f3007600e40088015014e0f641848335047e0f6c5508a2b0c1a0c9c49e95cb02121ebc72f8e5d2ace20bc50183c327c50f6e2ae832707b515760eb97a52b950f6e053803b007200fc49589450d2e0dc4a228fcb20521ebc1a4933502da3ff21ecc017064e077c1ec832312350f669ad8323132d077e19189b6820f0c9c46d887f0646239c47982db11fe1a6408489e711f101be26894568027005c38787130026244c48688fd05b60c9cb7e88ff10fe236c479935b11d5004e318806f020e005c00988d680c717c41fc4013802e18c4549870f1586077c4f88267002e235c1178013129a04142a8832117f23ac44c289c314c22aac35b853914821a5c21e8d868027005c541801300c60d2419f815b23dd018e01d8039148204247e2806321fd004e009801102c50a0e894901702e648c20efc01703be235c00b894d0bf61c3c561861b007200f401f82673102029c3b990091cd64064af2883703ae0f6431f8aab0b0a3bb20efc0170e1e2b0c2a88321101a26144e18275067661fc46b406f83be0c9c03741df8c62041e036807104e501be389870f00de1c4c3878017007600fc4688ec7110a22e4b7e85f70d32229c44b810906e244ac31c863d2bba22ca037c2db007600f4133806f151624dc0eb910f0212288a037c2db007600f40378aa71292075c8878109147101be16d8039007e5bf4037810703ae24ac4ef8922820f00ec01c893d1456277408480a71f8901be01d8039007a402488780a71e0e2732031c16f21d9005e3858016805f0424bd04017805e28d4037860507ae00bc3848063002e28e45158ed506421a444b189971d56229a031c70900de1814017803f11e624ac51c8627149628ac29c88a7045e075c083932512d2215c3b78063105d041e405885512d1) (ReplayFast.packedGroup 6 0x18143858a052e3e256c44e88ef067608bcc5d870688b3092c461800300ae116434980590e1629cc54587d70fb61fdc42a93632639116612588c30006015c02c870b146510364fd853480b3169c7ce4057945214ec359861f00ae01644b7869326ae218c3ed8a8b14d1016601b803305f21b0c514869300b2127c2588a49087a11643eb93170fc61d64383846d04ea0cacae34059945255b449d8a690d262a2c3ed885512d222ea02bc4fb14d1014e001805314521a4c280856914d1014e38588c30496186427e83850d3e1acc02985850b4e211440d87eb00ae25e417c86c30dd6127c9d78a3280af21149e08863067a61f202ac2df0ddd014e125869f1e8a1c2c46186190006143c27e86b300a65674aa288de80a713f41c2861f0d6614ec029805900ae219443187cf280e1f9c2b385970f7a20143e887f100aa045c44588df045e02dcab384390819015602a805908e211bc21e84ac90f30cec4e646198c321c2c528971f12ca22b442388f48c331a7c25886c117f21baca3082df05f21c2c01a803312f2250c34a8277053a1e2498b95448497000c4618947158221e4552824b14b21accbda8a790c3226ec4068a0b146e242c21f8335252120363058503272a51242d4880d2bce27aa30cc60b10f200dc045803100661bd430c8a0b0a0618b49ca94490b5261e47af880d13d613ec7e9814d0a69186627b8a370d2615a6545948728a9092e1258a0b146e251c56085690fae1fdcbea8a788ad31a4c30c424b946e10f44a38ac10d2600c401a856913d229e454587dd0fae1dbc3fb97b509e651f42638263119e174c2e2824a8ad328dc34986052a021862001c8c3128e21ec300856915821a44520880f0fbe000c30c8a36800718044a38ac11482203c3ef87cb100e204c348850f006200dc51b83e507c229d42e580028ad321ec461894d0ad225843008a41101e1f2c40588550fbe201c40986910a1e00c401b83e507c229d42e58003142e2fe4c5189288007014c02a805900ae00dc0198d1508b612ac32d87f10fa6000c21b85870acd258634886011482203c3ef861912c2230c3008a41100e4c5c516c61f10eb13fc9ab4619806e00cc0f74569929a1a443008a41101e1f2c3ef86b310221e44403881307ae00dc0198a2d03de117c348854510ea187c55584bb09720e0455081eb0c3215a451985850c9d2a8636182f9006e022c41a8995154224a4082828101723d1416c93792d623afa555c2f92ada2aaa516c6b305f2143c5168a170c3e12c45fc8aab8dde24a42c28aa10ad263644ca4a2d80a6015402c8057006200dc1f28a751a2a172c24f84ab0dde1fc42c280030acd25364a38031006a28fc4a68a8090f7230c4a38a2d13a627bc488887b09be1acc5558abb0bee2a4c403931710264da4b9f8619066a260c0f5883513812aae3f4860f122221ec35984df006e022cace833f10ca2aac50883cd28fa310431696ff0b0a50c2555ca810792164c46a487b92222a0443d8545006a2aac52f84b117f2252c34c8aaf130659fc5098aba955f00dc01982f90de25be49a587b909f64532555c9111502151401b844509e651cc4328817280e0cfc555898305f2528c1c28a3f14221a5cbac95c915752aae0f889752e7e26f42c28abb18822842553c9fb0a6d2a8601a803330ad28b64a38ac113a717fc520880b10aa25724a3c031006a00dc4e98a2d154a0c9c4a38323119e4c944dd8603102208c4c844a2d8d460c9ca7a894713d228dc5168a7893a700d401b803313a62a844588327064624b450c9345133e1a6c3c598569543274c5508327006200cc49483232b22057448c4aa1945a00c401b88a50c12565419187c5132a1fdc9a08231109528b61e38031006e1a6c54587dd0fae1f243fb83e50c120c8cbbf888e93a75bf401a803313a60c9c19189211396262413c8a2c953b00d401988831176223c34c827930a2153a549c035006e161c2a64a6f864626ba461c8c314dd10b621683e0945b10fc34d97c52f860a7a2a7c035006e1a642a7493f8e9a10fc3ed97c49187230c55a8a93145a19544d7869b064a24fa32ac6570caa00c4019815d02f258e43a44a93806200cc0ad81790e9a1f6c5168a8b887e5f12541c7db0f165f14331829e94f700c401981592c9e5e2253ac031006e5e3a535c3050ddd29862d39394918729bc4618a2c94b7601412348c38d2610fcbe287db10aa565c4614a41806a00dc348854e947300d4022962110410046008990a89e300442784a3580225b5227cc01109f128ae00895508c9f00443274a23802254da50dc0112fd512260088488801700440054a1380224d62506c0112bed281e008959e94070044ada49fd8022519a4fdc01129bd27de008946893e3004493549678022259a072c01101c927ae008941093cf00449ef49e580224f424efc01126e500b6008802c8103004404049dd8c4e26724eac6770dd527360f889bc9387548419d8335192526f66f393cb30f9246e1009515043e1bba3f7c13308ca100c3f7461d8c3a246a4dbc69913cd1576118855c8377098c0dd41f3841207ca4dad7b52a3926ae34193808483171c12049a18e3e57ca4cec6b51841266e3499476932f1a4c9ec49918d263b6a486c6bd1219262e3018f84920f18b448348ff8bde23fa4c2c67b0ac525fe02089fa8b7308c42dc497b86a2)))) (q (q (ReplayFast.packedGroup 6 0x351440d87070cba1ec443dd573180121ce287856509ca1c44386887319ba02fc1a0887b07fe336243dc56509ca219c388870d10f638644398cdd050e1bd42a68e570d8a14fc5628dc5301e37ec3548e5110ba1a144fb97ed1b1521ce27288670e22159438686b710e521ee27288670e22159438686b510e71c1c40dc6271801195613f93308acb183405f86ff020a1a1ca79989d09ca219c388878f101e0c8c0b38d0b163a309469b85650212075c9ad8585053e33b432e8c4107be1c1a186c15d266902fe05f86550a2a1394389830d0b2e0c8c68447e3963634d43de81d70b0a4cac7a285cd275232423decc231636212469a459789ca059e0ae88670f62059a186c8670a9a1ec41918569135e165c0b3c30d0cc6059a2b4c60d0ad1195628a8711017e0c9c62987b1064637dc68540bf8e2202fc28a84d38e1a37ea05fc5150e261ef43f186550d7e143c38688050c561674be784d31ba632e405f987b05f227ac25b96e8900b1c346fc46558a2a139443387130a9a143c35a987d0e0e189c38686548fc7145427288670e26153435b8707309a189c386850f0ca91f665ff8bd3280a2f9232ac6551bf11f1ea3e84d88f7b1c3428a84e510ce15346fa465589a62fec2ce8c4117a514560ad85148c330c8c1938c228b8f1204003459782ba26ba2b2cd37184a212458e45158a1e135c272843f31821f5c28a83230aca1bf4433854d135e1c443c7850f0e2613542cb8bb516fa189c1938f690e0e309458e8d370ca21974c5245978a9a26bc2b48bb30c4e0c9c3838c230ca21adc0848c9108ae127cabc45698d7e1674a2383512921159628784d310ce15344d787110e1a351438687131a86153e315860f2bf5153630f93668a2b139421f88670f62059e264830f0cba059a27ec7d70f121a6c08488eb2ba2115a270c9eb0c950f56363862f2f9e638c0fc84ad13fa0f54a8844ad8d8e18bcbe78a2a885b029c3e4876f297a0f8214ec4572abe14540ba424ba73e108a029c0b101660084abd40039186000c02980350066092c190842d152e252c46a829d09c2260c13b84ad1552153c34c985089c300dc018803500660be43618287106a0d04b0782d7269644647e1911507de1372256c8d5095a1c4c55d44ad806200d4019971f0d66260c30f8911045e0cec12787690ee24c5c3a787070a3605ea14ec5c70b82180c2fe860915522aec4f784ad2e3e31043598983147e2844488869b053a13b419d986c885b10b4303870d116d10b621689350d2a240c42a829d144110b6216875110b6240c37c8693125110b601880331671092e4618053049610b44e044ad806200d401b85850b4e2aa4301854d2846093a216ca7b1221092e125842d0c0e00c401a824f0ede215cacb870d144110b6118822f11c9092e4478a7b10f9015e81c90150aca4122029c031006a00cc193832300ae092c216989d313653cc2fa8a9d00a608c4127876d0ee2202c3a787cb02f6138425689ca89c300dc49a9325151112b601b80310959014e4c489a51366014c4d4442d8dfa00d401b8a21139622944948995268a1824118880b0a9e4cac51487710f9610b42148a3314c227d2125c035006e092c4c48919111e1a6c14e9344849700d401b803309c21a6c13c829d053e1e3c3ef83d90f8e1d340188037006605ec27e88b70496225227ec03300621d340bd8035006e4d1429089d889c300c401a8037006624844418935268a08c43ed932b07b21dc43a787cb02f6092e28f83e080af1a74379824b125a24a402b8918849715a401880350066092c27084fd146622944ca85fd0462057412797ab02f113f634d829d0ff662d2270c031006a22c44cf8a1914e617f4118869b049e0a743b6424b8ad214ec27e84e1133e28641258a4504f21a6c35588cd087a5eea270c597132a285c0ae865504f21384222876326f9165e0188035006e00cc21f869b08b60a743f0876d0ff61e44bf9829f04f2263c52d888e8ad32694510805714c913f6360824b09fa269402b8a20849700d401b80331162267c50c82790d360a7c3c6878f102e1f7c99283d9049629a227ec031006613f445289950462057413c93ba89fb1b0401b808b006a00cc21f869b053a116c3fd87e12fe61e4414f82a104ea09e413b82df0d0a263c4a886eb08e65c7cbac405380a6576c216c031006e10b2256c52307c111be36084b128c10a7601a80331505092e24f946080af00c4019815d0caa24fc0bc40538bee2a4a001c24b1186251c00180531552015c52f829d147e127c01b803312220f643ec947288db13fc08b93e110e911660718272853b230c4a380530496000c554805714be187c359869f08b23d14377898305be0bf414e894a88b3015c52f869f0b0a116437586c31306187c43a8865280e25d448844598c3e1acc16f82fd05f2252c4c1829d84ee0cf408b943910e9015e30f869f09621b045fc86eb12960b7c17c898300ae218c9ab84df0819015e13b803500661e2c14e869b147d014e12588c30006014c02b845909be11b420680590e1613fc528440d8d3e12c436086e70dd616b417c830508de013c206446f8d8212c4a32446d88da13fc4fc86c128c212b2236c4b109fe27e222cc8c30006092c02980570c3e1acc22c887308da271c23784ad8e162812237c69f0b4e19341bb89eb097629aa236c031006a) (q (ReplayFast.packedGroup 6 0x7c447288be91df145c1f048e5a72a3d3467889bd19fd22fe6808d0309ca4ee43bfc2632e4d1dd645f860d0d3a3d141918569135e22c4193861f182e32145878d05174e180c11781f10eea337c6208d0119e20f243bf4775845e075cba4932b078a1da467887750c5a516c12d48df990209dc60948d5983609dc64448cf982e09dc64248bf86462e9c2c288cf064615a44d788b1064e08bc60b8d0503ae212445f8806919f0c8c58748c184ee2bda45fc811262e1dcc9b4932b09be140466f975919e122c619183270ad21a74379832b116255e436182f91e8a42a4b8f83c10b0a1ed4025919713d6004c2f09393066e048c2b6875f04ea22fc19f8ba6917f230445f833f1595230619f8b84917f0cfc45dcee7175d22c619b88b0916f04244db48b1867a22b61918af70c1a22945c9822f190a15a44d7861f0a7632244568c81272a1824c468c830ffa5f2a456c3270646300c34d869d2dfa31046458c832c6e127c25086e70d82321a452c323190a0c9c6018af70b0a169c646935b1092320440396fd0fee322cc5a8c88911716144c5487782ba5274bbc4471866a0cc45644239a6524f4c736400f96b622945ba800f0472222c58b834116062b5431384fb26ae21849e988a508e22dd220ac41510ee61e2238c4fb16864474be5870b16522cdcbac8b70801f222c58b823915aa189c1a08b0316b613ec9ab886127a6003c5b284710a062cdcbe58b4288e3222c58b823915aa189c1a08b0316b613ec9ab886127a6218c3f386b70dea2d442869403088a045c5948471070622b43858b70915b18b449b887728fa5bfcc6648a591160c8c58b400f8e1a2dd44458b1704720d04581871116e6003c3898b70847308e458b888b91162d6a05cd66f01710b8635a84f311a108e611c88c105c22dcc1918b750e1a1c2c5b28b71106a0be411b8359043609c44b396e92ec207f2170c3230e122dd205cc0b924a6220a11ccb0304722dcc15f8709162e0c8c5ba4239960608e45b8861b0e261c2c5b28b75067a0b8427d8b5a85c35bf45948b4316061adc9da8b5a84732c0c460800f16ea1c345b28237067a08e211bc1b7036a08dc27884b90c9d08e658188c104720d64137827115aa259c29a96e90dde137c5b785852a6508e65818b430d6e0b7c17e8aed04ee58a40848eb931962d6a11bc1b7036a13c4aff400f8d6e22ec45f8569064e1a745b78aed064614ec30f8277162e0cc44528b6516860424277869b0e0e09dc35b886310c21e2c41e932905360a7c220844327660b8411b8239001d2296a7a8b2916862d6c34d97a2913b030c060802300ee4e6a44ac4fb111f0574aa4488b96860cdc0ad84fb2abe1ca40b3488385020bcc0a2487d8b0e212210ed39b043a087c374487b8fae1fdcc5a481bab7631d434d8dee8fc70efc3ecc36106f91e6e198833b17091df60a185550102399c0604771806203449f9470182660e9c2328a2e8d7314f434f86848b2f02fc27295068acb13942b2955f189d15960ae8a6e88d721fca8492d287230534b5c438d866a566a05fc4e510ce1c4c386838d07221c1c3138bff10ce139405f87110e261c341c68b7d0d3a626c30a94f30ee2203c19383230b2e308c3f18cea8723139443387110e261c341c68b7d0a1e153472080bf0f62203c32e86b70d6a0e442b294f32afa1864149832319221a74235456599b6385c5ff82f92a9619542c28e4f2ae6350c5bf8849064231f21c8c4e510ce1c0435b86590e221c4c386838d16fa143c2a68e41017e0e442b28bff1b86201417c83c92fe61ff432a8e4f0b262dfa32ac6bf0b36172634f86e88acb1c4c05f870d071a1c445be86590d6e1c041c8865d0f62203c34e94f32afa1864149846b9e8a0c8c2c287bc8723336c6548b9d31360f242fa8b07045e1cda1c6c81b0aca02fc43384e50caa1ae41c6934f17a61c1cc3e86b711162e821c6c867017e159440d86550d7213942e48bb7071a01cc1c1859d0e260ffc62087d9178e1ad422294010ff61f9c96f851d08d50e367b1859d00e61394287834128f62e84aa2827d17a62fdca028391071a3104283837b25111ae644186558b92206c2b280bf09ca219c2a686270e0e1adc35a865519ae26bcb8f8835068239345bd925324fa0c840eb8c7a8cab1394039859d1ec6195435c8d1b1b4e32fc1a08c412e3e494c975927d082638442a392d48d73143ca028cab19fa0d0466c46559ec61954039838305f25ba46958dd31a1a12041a0960c8cab0f24a3d8cb904fa5fcc66986b91615172640d856509ca219c2a6877d10f6172431382350e0e196435b86b519ae32fca2594050bea382c65545c990f6159443384e50b921c1c35b8ba08b9318942e4881b0caa3d8c0f5859d0d7e21ec2b287130f361c043ec8ba1088a09fc15e882b05be1a1c374465590f6159427288670a9a1ec466b86b70e0e173432a487b9036159405f84e510ce153443d987d10fa2fec445c0730b3a3d8c5f295eb2e3e0be4082931b17ee5ba49c68479251121ee43d881b0aca1394433854d0efa36fc315859d1ec607ac5e9934f277e098cb5a987b1b763534ac28d9890f7219c3d884e510f6206c2b284e5110616746208bc72e3e2fdcac28bde9107159427288670a9a2fea43ec4e510ce1ec443dc6270e0e1974ab8487390f6351240dc4e510ce1c442b2870d10e6) (ReplayFast.packedGroup 6 0x77e45883270d3a091436086eb2b5a0b0425b80390a8a0744aec85b10b6618c436681df05c60d241aa927f254e083c14b82ef0f461e14186824320660c3eb4880192d790b8e0e8869d048a1b0437588b1064e56b416081df096e00e42a295d90b6216cc31886cd05c6495c8529229249a083c1a382ef246e1e8c3c2830d0486401439d926112fe4272186c88904da031404042e38072151419381d12bb20c8c171816d02ca4792171c08511621b342b483270c62083c14b82ef0f3e1e9c3ae882302da20c418787b128121ca443486f70e3615342b28c6283bf0c9cad680390a8a57642c2808511621b342b480030c621bdc88d9145229a083c1a383492262442c06a82e305da0bbc1599835040209b48938783008a0ae439890e70746077c8a942e38f4e208c38d852322ad0b061608137027645141a4910a85834afc89c8349026a48fa100c5b3040109161608569064e22c404296fd2af20912160c1d10b625bf49a184bf028e0544060832302ca02140ac82c0848b0c8c12242c1a3ba09968bc818521110916122815f02ca52fa0e8d6fd007222c419183270d3a3d140e8826505c6524437786c10a0a5104b6f854503d20d0c16042e38a8a0c0c1a281e90a120b042738da885834b5c976854724fd099634e8f452dfa021445883270ad20914360949106a21932122c4e904ca15341228dac84cb218c43087db265209245ac8b3f15d223345a642498462572c9d98c08848b1894383987d0a9a1adc65d41d18d3a3d14b7e80390a8a22c4191864d06a20d541a38735292259c436080292f321414b8b9443014349348db817d241100e604288b10d9a15a400183270d3a0284b8f827d0b4e073c12282310072057418687af0f621dbc39481d12dfa0ddc62088912e4e27ac1318735049212dc2e294410995074619380a10b4e52bc2d388bf04f900e613e81cf0072302413c95cb0f5a1e2cc5b8cae807308c413e81cf0c621b3413f830b0f5e1eb4a03878b03a22e24631877f0071074613f98b717aa376450e81d0848b0284b8f808511620c9c13282c115d22bfc12293268583021413282350142169cb8f88b1064e15a434e815d061e1ec4a0482450e5221a456e8b0524da153413c853b0d662bf427288771e9a2d02132c0a12e3e02144588327158e2b245688df7048b021413f83270f5a09142e88235158e1adc567949d15a10916042827f064e15a435b8245158e2b5c29d8acf10ee2b42122c8b10f5a50d4042827f0d6e0b04a0488690f161ebc05086cd0ad2000c1938631071a0914577826505be23ac5a242658b4e15a4a4886c116a613cc5ae42458c4e1adca0393a503e2251401c8975092209849ee82170262032c1d4946a83a307c44a2803912ea4f74a5a82e304ca0ea4adb40a18ad222c4042800f0142375c6f5830d281221a429d861f0a9a13940bd8d552dfa37820bdc2310c121752050c085001e08c445883270ad21a74203871d1c4a15a419388b1010a003c118869d080e1c74366800318c2187c359853b04f2572c34d81090f5e1eb43d89409280e1e2c41e874f10d2348414f81d10882110c2a68e1b0a3613b4ad4817b01420f2c122471d887e05742cb8e3918d614ec359827910ed101e11894f5080e3894b978d7c880f14ec359861f080e318440e8c32880f08c413c95cb080e21dc3d786cb1ade1dbcc054407846209e4ae588770f5e35bc8c18daa837f029c044c15b2b21021620385a7064602143ba8569135e22c434e8baf0d66022469494f519ce611468f408989de153443093d3316a347a042c4070b0a1dd41918569135e22c4193869d010a2b7c0df80891839145630f86b3261e0dc40538807101e4c5c3e588ef0e0d06fea7a8c132ea6306a044c4ef0a9a21849e998b51835021604284070b4e0c9caec8775064615a44d786cd00061bcc45295790a2a2c4c30f86b30d2e161429d86cd1092180c0eb8807101e204440987df0ee6348441f81eb0f26198c220844311f2262c45d94b5026e08bc0df82ed104e093c3ce80890e391e4e24f82f90d861d6422b8275052a0b5416c8f3726f1145604284070eea2294abc849f064615a44d7861f0d661a5c2c288b1313a10fc42185151092201c98b94368a2b10fc58681092dfa115c58a87df0a29021613b84070b4e16143ba83230ad226bc0428b131092201c40989751175021613b86bb0d2e14ec21f8759010a201c4248aca880f1a747a28775064615a44d7853b11620c9c359861f115a200c3c98697121609dc47a8bab16261c9408481f1045e180c671829f18821e3467993a5280e20bc130840727b9242e56f8c1b0e4a10fc6099291188230523c9c6b30f26307c60d843f25223e7460a47938c3e1acc29d869b04ee242c5d58b13021207c4117829f0f1a1e249d293170f26293a485c69b11eb10fc43cc7590f12629a401c775064615a44d786b3116218340e793c51006347c21f9291272a33d2401c69d1e8a1dd445683230ad226bc359860d0a7622c43668003064e23d4a4886c1100609dc0eb8b131622527427988630a99200e34b8631123a2e1456f8c1b183208bc43c84f3100630546208c1291eb0b7c1a886470c5a23d460d8ecd182923d613b81d711cb632c58948bf8c9a0d44b8c86ef00565e723bac3230ad226bc458860d0d3a1dd4b8f85a70d6632145878ba7045e))) (q (ReplayFast.packedGroup 6 0xcc45874087810e2be232bc331193511061848331088118865d7833b191918063cd8c028b0301e403f82728ad70ddc3898bb3067632422b2c15b16251416282863d0c72485a282d1f10c6e47da274c3311729117631c92ae88871c4c6814441990a32cc57d9459180d10ce36097e50dcd10be19e833f1705104e565833b15ed0ddec34833506622e62196c377065a0cbc2ac87131731101e19e8b9286ef0ccc19c85590e26322a196cba3175a2ebc5d5885d174d0c3611881d7214e212422e898a810b02141998acc810f0cb45664039807221841bb803910c61f6c04386630cae09dc1918c812af2127c99e8cde810f021401c88630f161f6c43288170d3a021cabc8f450646127c2c2884919ce18441868cde810f104c53783230072219404393a519025f2420340878006021a209c41308531afc34e86110caa166c17c85808827104c1918ce688271afc01c93170d3a0f2a15ec6b70579101e1918ba287d3161cc1a430d82120b06c5b946f07b1075626a94f2807300e400181d52b961ebc3d6876f0fb61e2c1608d790c363af46bb830d0d82392c6b0430d8c2209e434e830d1aa50f2e30194c684671afc11942c180061c4cae587ad0f161f6c6ac82790d3a042447598b7119a0b7c0e781d71ace35fc3608611058107560ea832319c90ea60ae9728861b042447598b705df0b7c0e782c18dd6158424f836707b108ce2cd988883ab000c3898087864633aa01cc039164d02161918b0c8073000c3898b2c8007000cabc8039010a22c4193860d0ad2021c30081d5046609e41608b45167e0f1c0ae9657159d0b06c2788070f124c3c475858500a908ce5728ae915de2b7434b843f2efe057413f86bb2f3d075611881d504661ebc3fe830b04fe301cbbf8c0884671dbc20989271876602ca244087800655e404380390a72021445883270ad202d411881d5186a30ac6028c2f07521a5c13f86bb087e445a0eac279306a572c2c287af0f5a1bbc40b878b05be08ca05ac53915c22be45958b21164a09e434c86bb087e445c6fb4003810e00e404288b105de16142d98003018a0754c1a80b51136259c16040b585de161401c88b1010a0754c1a80b50ad20f2c1f487ae83ab02d417785850ad20c9c458803903aa0212001c2ef00720c9c2c28569116202d4042800303ab075418684068827180c1e297b90b262e2a203c03903aa180c0428231016a021c1938569185230d41d487af2f720f2461743a9810a22c45fe430d8462127c1868c3b124e0dbe42187af30310c361e2830d189e4c3caed8e42861b0f1430182310a721884bdc97b7263e1ebc3fe88070f8a2054185930f108a198c62396f1085212c462f41d585de16141938039010e02d429c808515c22b8c3008ae5261e201cc188ac680070f2c3d8874f0f5a1e2c3ed87af075220542b488b1010a00e404380b505de1614186983504f2127c366800307d22cac5668b2112ea04241ec98b711d60dbc0ea932102b205d21f4c8170c024c3c5988acf168a0f1411a97b8879722c4a858084875322c40428377a652542a186d835008e011445088c7113218842b5881510124c3c45442ef810e193401c8545064e09bc0f49777068e0d5445883812b5a0bbc912911302e6402a177c30d05de493c2a39242861b451c2a3913a85df0bbc2a3912285df05cc81a40b5864e183431680b505f25b24a1242e3a476489414b9102816b183405a93948583021c26a989c840305742cb41ed814e2b9205ac0390a8a0c9caec85b30c1a021c316981f07fe56b404288b10d9a15a400186310c9609c41aa8347016a48ec00292252206491c7fd8137041e0a5c06982ef0f461f4c9f981710866544c44340b58a8a576436686f7016a07b410081732059080629186f70e36035c2a2886d0fa610dc1b683a502e640a4209902a83db44d48898fc9227e148c1ee969d2276104c89e40b58d9a02d489f8523085e1a9438d40b582e6402c811902d052e148c49289671861021e01c854511621b342b4800306460c9c30686310de60f5c04383ff03da6384a3e8c412eb20d441aa834713d65764095820101163d8479c8f1f31fe02d47ba82112c5a3d2410783ab1099080631687952ee65fe4b638025005608fa0e8c1d10a42148c96e41d1a492147492340878ad20c9c0e8808705f21bdc3668631000622c401c85452bb25b241a9834506a25bf410080850b0a0b0428492e5249a49fc9539297027a0354290820d008a1c6c435886d0e625a041d392da810f5bf40ef808685830b041718b5909da2cca171c4e509ee2cd2160c603306a0b042728c3e858308c45c48c63187a0924a268c0883bf13bc6d440a996ba2b444a28afe810f02a40434169ad565ab40b440a9adfa1422043c0390a8a0c9c0e895d90b6262741eb88b10d9a15a400183230c1a18c437981df2d8e1ee41f783e92c620094014802b2f3208fc08885f305821904122808724fe403c8f2834902de48a2043c087254e407c8fa834902de48da043c20f010e3f4c81f903b052e036402383a50981021e107824301a209b43c187810f421ce417780a9052e021c87c4245a272409c0b891fc83bf00e42a2832703a2576445886310d3a1b3437b82450d821bacad682c103be49e496292bf22720d1c1a492a1247e08341718173204d0b8e39d92cb216e148c4bf886d0e35) (q (ReplayFast.packedGroup 6 0x1a741a286eb096202140018de530fe2f5a01cc1bf045a021436083230d3a00e41db8f4d096216143758cdf1642325c16f82790462502c19788f9281235546a88869085213ec2a68d56807306fc116808500720c8c66f8333177508b604280032dfa0a6c13c822d0c3a0a24272823910c21c4c2ac833126ae172c0b342899bca32c430d86b7291108b6191829b2dfa02140019319053e08b43898dd51bc61acca44422d8d3a0c8cb7e957902ca12dc25a8f4505f20a6c04286f30a7e1694273822d07aa4f6c164937e845b1bcc34e80852dfa185414d95791e8a000c191832702ca1b0435d892f053e0cdc160853f05f212d425b85a509ce4de4284849d0d060a2402681f90ae2279411642c18a7e013c1c9856f072a11d427c83d1045b17cc116830b0f621ca431983a90581139e4188081273a139c2ba85c689cf0cdc2c5885d0a1236346c784e7109921761e6862f084521361ea920902ba36322c5c3ff0b16142483048318096013400346338e26363a274c33509d10a460108290853f376c5ed97432e9a0a7a30ecddb05831c4c6ea429f866a25c4264429b810a0c8c0018d0903ab5bf422141bf837e021419380030e2631420dfc085064e06fcb7e8c4a837f02141938c2a810b0b0404240a9821202a2042c29f064e0c8c3198085183a0754ba34085853e0214193832300061a747a68585037e306c6118c13078e029c4ab8c1f085226bc29d861d170906fe042829f076e042419383230536237c0df88d485371b04042829f0d3a3d342c284b10dd60b7c191800311f2239c3c687c90536338c6918d1f278e33cc206c50308190a6e360869d09621bac16f8085076e0d4c191829b102b137c29a4633853e0214360869d0c660edc7a684b10b0a1bac40a82df11d61e249a0984a905f1e24411d3412815205611883270646000c34e88150f06319438d972e902b30bc3e58c048f0708c43c183e318123184b9986110f5e1dbc3f0d86f08590f8e05385fd04620f1cbbf815d0ffa20043e4876f28120f8cbc886352f291f2e21f93148f070dc4987880f10221f2c3b98231014e5e4431e83e08c670214118829f064e1e0c3f08c3109aa317ca79977f18d618cc3fe47e1853e0214360869d09aa53cc41398111ad91e0e360832700061a7463688271c3d0a7e36083270646000c34e96fd05820a7c70f8c6d104e34b214fc2c10d3a0c9c36086bb2dfa0214191829f183a3474084878302ca056c878834721da099c5d6479184ee322a3c1c3232dfa0b0414f8d1d064e3074084815b05df0c8c21f8327183a1a6c001856b30ba55e43fd849f30590a7e04285fd0582185434e96fd0d820c9c3c18c5f053e0ccc5f3429f84f2042434d95cb007a1eb470d87db0f1623ac177829e8f0710fc0ae861b066e522427d865d09911cc6026821f01010b061608327010a0c8c001871318ca308c226d8b5100250244a08b8c85830214084845b0582113235dd5ad0b9f643437544c7a8de62da226c32300061e0a14dc69d104e10fc084869b089a0a6c2c2878911f21fdc26385cf31961adc35998df1919116e08481b3316a056cbd68800889b042434d869d29221b9c16f849f2ec50b0613c8231015306cc0ac9651281502163608815010a02a4001869d058102a60428323162a000c3898b1a810b02a4042800f102a1b04191869d29ea3d3425893330b0a1bac16f8345321a113457b8b0d04ee4c3c80388e6889b042429c869b04f223ac3c68789102e4c3c57c80870d6e450489d844d0eb102a640a869d00060c8c1db9579093e02a436082c1904e1cc2054c69b162a04240548457087e2c4a054c7d70fee62d45894085902a0c8c04281090d362c4c21f82c106ce116c3eb87e10f221aec1db80a916291aee34d8af704ee62dc0e7976f135e14ec35d8758858310fc19180850c22205434d86c1064e1a74379933b2fba15842cd81cf038207144d786b90a760a2457b82770d7621e2144c6c12af20be423b82d8815310fc1b3887b08b5021630886c1102a0c9c34e86f3010a55e417c849f01520a24bee83670d82042441383d90fae4d04bc48ad08153127c34d843b0d0611dc16c82d72c1e0cac2b0836708a6613c3eb40858d3a0214b7e86c10de6184440a80a90b365414a6d86e708ea1ae2054c2790d820424054849f1046209c41787890fae0b02417d341284e2b42413c279087e0574b1c84fc904709e434d86c115fe2c1421f853b09fa1acc3ac40a9821209e434d86c10dd60b7c47387890f1e1fdc3a787df01522bfc580843f02ba0a72054c27911ce1e249a0942715ae09e429d86bb319602a2042c81504f21b0434e842910462cac29d8085076e12c457c86eb164a1aec7194085810a00e2411d4f310462054360869d09aa0edc57f843f2efe1fdc27e48238d8253cc34e84d509621bac40a82df04f261944734815864e0c8c34e8adf102a2baca7a83b715c22b7413f833115d25dfc0ae961a902b0c9c001871315e1204e3898c1c90131afca4841ef887a5eec0f74803a6b634220b3c15d2eae059a3d0c1e92bb20c0c377479f821223823cdcc51188e186c4ce4793838a079a3c1c7131a451e0613c88d4807b09e401e477f8e2634223bacb5f1c4e60d4691475d96821ce63898b468e6b111421f8b3c8e632d643898b5e8e3b13ecc06471b98460cc460746a595f6) (ReplayFast.packedGroup 6 0x331201ec1e9321a0d1417c82df007200f412482c904f210a417083310d6e042475c98ca85c309e457e82e1039110a657f8429169911063898b4e885309e434d843d0d7a0f6c3c488ea87b74d043ac85d127650b2612481e905f200e41938add15ce0a861988ccb15d109260f48231007a0be416f832704920a844758279105d0a8660483e3180a1c4cb7e8c0a849307a401e82f905be00e4193869d0c360cc438997330f5e1eb4a04876f0f1621a4475823310ea3162119d4f5046630b46658c2e846708c475a8782807b07a417c8039064e0c8c01e83310d4a32b4603823104f232bc0e4c15d06221ecc936403d807a186c0f48039064e1a7411981c9188e3734ae587130a761ebc6e4931329ea353c1e38dc6839307a41198231007a072437e82f9064e000c34e8ccb1bb20924624861d07d21ebca7a8dd70ede1f846a84233807207a41198b3c807b07a417c8039064600f459e86a50467332c59f403d864e00e417c81c90dfa08cc0f482df000617f4220832700720be40e486fd04661afc0f480030d3a0a846eb803d18910a860ae87ff0f3600f46e54291a1e247440b98fea84671a7411941e983921bf417c8039064e0c8c001869d03d2342458782910d7e0a8468282338b3608cca6d933b0c5e53e2150c5fd19fe1a7416484451a010a466848cff182e0b7c3198d010d3a075612381d519bd091e22284f3292e1ff43e4876f048d07a60e486fd00720c9c19180030d3a07a4150829115be307c60c8c23087a0f6c3b487c51836091e05385fd09e64eb4aca863d06ce573412343db8fee0f6c60d429185420f5c0f482f905be00e4193832300061a6c1488d351922345ca9384290d6e10f44738665135d0a4615083d703d20be416f803906460a446438d130d6e09dc21489af0a76632c6874291854264341a882f905be0c8c14883a907c3029c0848327064602243c0430389e64472150c00306460c9c01c82f905420b7c1818c911a2e549c67588e72dfa1e3c69687df11990c0e01c832306063384186d6fd0e263442181d90d06a20be416f832706460a4446f96fd0e260c32148c6b5087a042434d88e70f121d64759863d1d8507a617c8039064e0c8c001829103d20a866098c232dfa204a0f4c00306460c9c01c82df05f20c0c2a281e90d2e14e4c8683510542324468b95270d6e10f4a6b42a18d2e14e408483e103ae443c150863924de1e321f0cb1107521ad4472429187c22c4458d8af715be10f435a827705210f86053935b0e4a300c60c8c230d6e10f414882410fee23541edc4f3292d09061b888070ed21f1498783e1048218ecbae42918d2e14e44918759093e201c1ed930e83930a4434e86ff06060c9ca7981e90c2a643417c83230392157422580870cae104c221444b9826339c58684138212075c88c41c9852253cc34e86ff0c2a0724b47867508760c9c2fa990d05f200e4191844b08d6104c16486a488d7188433a837122961c14084846b1835112e14894f30d3a1bfc30a81c92d1e19d421d85f5321a0be41938331066a112c5cd867506e2452c382810908d63022225c33100720c9c191869d08261a946568c070a721ad434c82790eb2531a220c3310882301a209c323285a3412164c539119e305c67f94c70d321ad43ac4291b21a1a7437f861503920d141a98039244602c4012802108950876925914302da481a0e4c69d0dfe1854191832705f21bcc2ec82c90dbe1a1410e80b1321a1b941a283530392488c34e86ff0c2a0c8c19382f90de6176416486df0d0a08740588412843b008c14841c98bae15f40e4821c88271a7437f82c90c2a53cc17c82df064e0c8c00185c706460be434e86ff08261b9430a94f3070264341a882df064e000c238856b1d02162a2b5d4f305f20b7c193832300061aea238c6011d0218ca209c47108250cb60e481fe85930d1434e86ff0c2a64341a982f900720c8c0018537065a15ac9119755059115ae1a983450ad50cb6001832305f20d4c34e86ff29e614dc30a832c8b8f1c6c60989af19d6237c67385c716191c6e17c82df0662021c64e8c9f180a326c2c3827911f11576191855c8d771aec60b8331180d1aee35284410c6726bc4678d051a12171e2c388f8888311041988279196e32cc31c88f88b17162c1b883311819162e95492f90c721c6a2b5d24b0a424b8a2aec4e919bd13e608a88c502fa061484344e78c7a09aa23ad1fd21f20a5c8f2444386623012164c23905910ede0ae97252de10ea613c88c0861b09e43c8430b82e205bc88142c98a0e0a2490482c1866e15aa14fc0df01010a6e0c99190851305640ad8d1c847313bc38e422da08e48740b8915e837f0cc42ae408584f20c3201cc085064608b40018d09088600e40428323045a2c3c05383b7190a0cf40df815b1a0108b6116803904720cdc0ed423982b208b41188039014e021419380030d3a0cdc99b87af0ede5e440df8c4b1bca15746f086110c7a10b20dfc1bf00720f5c36083230d3a1bcc1db84b10dd60c141a981651fd6474477e8c43313e41f40c2916c845b02140018b470e722d041db8afb0d6e186ca448b3e83b705640d99512837f1b0434e83450dd612c4042832300061d740df877f1a0506fe360869d068a1bac2588085064e000c0df8c510e26312a0dfc32b0072572c3d8874f03b600e419582790d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc042817d030641c2177c2ef010a396a177d07522ca067c8ee42e189623d2a164c69b2b250a86082981a849304cc23284aa848f17a42f084228483155cb81969483df03740eac39708325a120e4c73d2be902d60a884be81130dc400740878ab20b945be408582fe3982036c07b2de900f683d91cd030a45a201cc90d1b9d000e001861b010e00e404281d500da042419180891626338c053803d0e9a218cad481790302392a044c03900da10f427994fd0ff600f6043806d007210f404281d502121a6c01e832706461a743ed8457093e55e437586bf135e1d8c1d483e111bd021eb7e8039010a0754036810900060c8c30d87131a3a0a24177899c80730214001803906460c34191808500722c440ea806d0212338405380891a1d021600180870c3607a403681d5010e0424c24869d0072000c03681d5010a53d40438d5f046209e441383e303921aac35f8d650a7621da043c69d010a53d40ea827900da1a6c01c808716462d3421f88272efe0edc35594ea810f075413c806d02121a6c01e869d087a1ad4043800f0c22195405a8b5d0a761d640f78789098d02d635a827909e623440e4408780da075434d810904f21ad4120843d0a721d6434e808529ea0c9c27e86c30d7e021c05a42418a720dc40f7408583aa09e4036869b000600f434e861b010a10f435a8713048209243ac883d10c6091c27e42498a7214ec007865516cd091e361887516010906001861b03d202160ea827900da00f401c82410caa091c11880851c0e14ec35988771bf9091e00180390881090600180390882075413c806d0212000c01e80390d3a09040eb898b316e16142c387891e8a52449a086bf2e6632ea120c00300721c4c7024233893e161442141d58d3a0b24a7a800306460c9c01c806d03aa09046028c1315c25ccc19887af0ede08ca120c00306460c9c01c806d05c20c8c19380030d3a092456f82410c22091c60d4241864e0c8c1248adf014e0754601806d0006186c60f872504824c5c43a4249864e075412482a115b9092612480028593000c19183270072186c409871315d607a462c41d5810a000c01c832706461a7430d81d506ea0b24a7a8c1303d22b821bacc5929ea30b20eac06d000600e4193832305c2075437e80032af201b419383230d3a127c7a28585087a210c1ba8adf1836091c60f43758d6a186c124948915d10b26193832315d607a460e41d58d3a1bfc30a80030c3600e4193832303aa0c8c193803900da000c16482e195ce30641f18c5685930c9c0369579093e1a747a2858529e60c8c001861b087a210c60f81e9001d07566098ae103d230b2042c713000501b60018039064e0c8c0368c17188e0924572406d83aa01b40424275aa164cb472541bfa4fa4af414b9142810b00e40428735167d021601c8b3d0d6a0c8c58782791ce61eb419b950a80db0754001803d064602140df88110ee601b45d341bf909221f42c28809135d02160ea86990a72000c01e80390462021436181bf2dfa1c4c6588dd52e5a3a420dfc03d0006075404286bf0d8608c40eb81bf10fa0fa4408855d0ee64caa0dfccb5037e355a042c5f70d3a52442c2808483ab000c01c83230d3a09d467f8b0f1a0a18440ea8d0084eb000c01c8275167a2cfc30d86b5291109d6001803d007209246e586551b9a14ec6e3861b02f6353cb7e87131b91092630d81e98d6a13fc9a4400380720c9c00182c903d2373c6288b4704f210a20f4c2c903d200e419380030d3a09246078af118b655e47a2843d093e161413a8843186e5bf4636844d18c909d634e83270072000c62d8af104621b0c01e86f318e614f432a8c790a76187c6328ccb103a07241958c3704ea4e4c1ba95bc84930b240f4803d0072000c34e82790d360b841248b0716aa003c36186b5087a195427e978116ed092600182c904f207a401c82310796092465e43cb859208c434e800304f200e436188271bfe10f441184fc85c30b2413c81e90072000c34e810907963d142c282e087972c1c4db8cc485c3042429c869b13162d5421e86b50f8620ac40b87df261e233459696fd16d10b260f4803d00720c9c19180030d3a342464886191a2e2c6c7a285850592195469a87bd26b6203c67587df2dfa233469642c98d3a3d14abc83c1093e000c19180391a2e1ad4684843d0c321a6c0848b1b135e14ec164827505c234d4b0f935b097e53d467542e18d3a3d142c29579093e1b0c01e86f30a7a115c3ee9407107e07ac16c93792b810b2634d8bf083d300f401c83270646000c34e952703d2342430c8d1716361adc084869b087a0b244d7853b0eb21e243eb98b7039e075c69a86112f521582164c6bf0caa52444458d3483d30c9c0018039088a0c8c19380032a4e00f401c81e905922d5417086b70f5a1e2cc5b81d71c1e1954709853b293a37fa164c6bd000600e401e8323064e549c0f4843d0d360cc44af8861059228b41988ccb1c590b2619886bf0caa52442c28ccb0ee907a634e8b472e6650249a0886903d237cc35f8655079637b20f4ca2d1b9d00f601c832700060b7c17c81e9007a0b2422183db088b316c1988ccb18c9110e0f48003064e00e417c803d059209fc6e78b47085308c40e48dda87b71a6c13f88eb0f124d04170843d0d7a0f6a170d73316a90b265838cbd181e08c413c82498392) (ReplayFast.packedGroup 6 0x63c85e497f8e263a9a01fd813007e418c0c3908c92f30cfc19b840692df06240c6906e92cb24fc0b249619a76499a4afc16f1cf5256e0c1818d210d1d660d0917289fb1d6426384fc92af1c4c3858bf492a3011c02090c89287250c7cb494d8d3e16bc374494ba2a2483c0b89038888f59c43dc84470939251e8ca96bb093925164d08b6a928718f47ad483b85a620ec4a0c5e90bc21092436c877127e5ec443685d12f2d24fe37a8bce92773fec1219224926f0adc15a919e926b095480848b387821b7426143f19166222c31e83f0925f001c3988f4488bb4adc22e930a879f53cc1de83cf070124a6959863d260d2496983904707ba4bda3e1c7c322a12396056807703c516362c688e49247150429f85e90bc262ca490c73b1215217642e9212923b583ca8182d48193035c06490cc923304ec09791ac922348748af816d24cd242e823921d02de499a47ccccd063d21768f9863b243d072e42e81ca912f225c80148f7a4be45540b9903c91eb00cc47b424ba0b23eec0b8908683970f340e5824b07f9222647a8889030606248bb48f5a3b6463c0ca926691df05640ad8d2691cb360c6c0486bac8a1082426c86b25f520f60a696a28f231e4493445c9907a484a2c3c84d24d10d862c3800e85430bcc44182a106c21722470c43f099101be0b9806e8b9359c43a385c891bf000c26d48d1830605fc86a486b8812432a408c81102de05b47e3403b8f1e18f401d478f8f1e43cc43591d68f1f1e3c435816f1f991e3e3c791048897187423581730895233606980d9019a3ed2465d70d06b121e643c9246918f0084b4543cf87fa1854a7983fb079e0df22cbc3470b2d0d2e2cb834b061900ee01d9450918b0c543af48c189ae22a245fc4d72ee922ee26b81ca8b871a4c2e148b99d0a3b3a459d1550c7a44ba458c83d22e6420c0ce9202907b22c441e906c9163065c0c891b0913342c48d2819123e51a66bb6863d113118ce07182da8c031f149279193032618ca235c6990c7211aa225c6010c72112a456c35131d122a645888ac914b3d6431e8f948e7f3f6439f817f02fa41a22cbc03d116622944548596916318f445848b38c7a00f2458c637256922b6956863926111e06940878122a922a60bf817d0c7a41b2452c63d114900f601e88a902fe05f483148a9a11a06448c048a781be0b6a452d18b212e06448eb48a1903a291a44cd21322aa05b492f48239b2a3b1227cc82309f222e4462483d832642e22afc5a5010115462af8551107a4a92448d6231e0218e47ab488ba2aa40f40b892128c3b498c30e4889a43a05f48e44887a446221c43e42a5854a540a3aed7450f52058c4f3875c910f488c0c387e090fb463c0ce909a8f8b1f14905817d237121ee923918b0326475a43cd02d02e644fa031c5df00c521deb9a884290db0ff401283d1299d21368b081732091204e42692348077204c01d816f1f8921ae0b681731fd91e363c69058909b40740b9912e908717642f483f4907b0964945482f81da62123b9c3a50ee65b5c0c290c28b17010c2c5482780fe209a142c285028920ae03c80750985209e03d84c2904713e48bb4471828e11c240ed19921ee05bc7e84813807643b2408cfe902e643ba404cead1cca514c72f816d1cc51ffe114829e8fc33f7c0b990e48fbb463c925819323b51f160c0818722f5157e2af8550848f58b412347c382e640e23dec2b7272d130609d84c08f375b8c057458d8b1e16346be4791a43e05b48b0478f82e23ffa3c6c1731f751e264f384228f0706340bf92148f030a5c964477f85c642940d1914f21151d8e58c97851c991c76019803700623f2a02dc1e100b61c72332c6650ec51dd60c381852171162e023858a8ee70e941d591ba841b084c10691108ccb035433247638cca03640688ffe806b00cc01a80311f851d7604984248eb3427c8c9819d249d0dd61ba92b923620ae4949437586ea46ac15a919c86eb0adc15d928e861b0dd4186474d8bbe2a3a39fd07f030a45ba39cc18d20b91cd683688a723610f4e21282d307a60e6a186ca55061a41d40ce91648e4b05f40c3818924111c863c981e70e3b150c342471b8e421cfcae946a5809a086c04045c78b8e47bc0ce91688b8f065c0c891a2876b1a942e34217842e0ed236fd175030e481235dc71311950a7e024829e8d4b1a940bf817d20991a9686c819120a10dd618683750316061c82e4699a04218dc80d46658cca033c06b901a8ccb3fdc06992328caf195c34c86648c43188484b469981a603347d746659ffe031c84b4657819e035c0648fb88c67477c31b91d68c43229c92340db8092036c040461da46618dc91c4601a26618dc89645f78bee1c3c56245f78c625ed22e8c5db0bda0fea2aec1350ab9171e82790e9030a435a2cbd083030a45ca2c3c58f0b0e2de22c5c04120d515ae0c6818521cd157609c812d23191516097813d21c513f60c39072898f06140c591b888e303d409243b5876a59da236c25304ae4152235c63d2081113638988b2889718f48ac44458e26634a221c5d90bd20fe2220c51722bd10a6214929f041a49da214c20f042649c21f4d22d041248f21f1c28714350f8635a846c87b70a3c4d543cba91637921dbc43f0b2d0ea6362849886eb45b48e8818520f90c3618681970302064c82f430d94aa05fc0be9066810b)) (q (ReplayFast.packedGroup 6 0x4dfc1a490e5065a06fc0989125126e28e2229c1cf0c9a0a840e784b7096a24a437285a70b66183c3f480030c9622ecbba990501c21f8c462835886df565c4ae800e85431b040e784b50542216c08282fd0dd20a942ce836f08a61c346a98b411a0652846f08de3046214e430f85d51ba9114e360810505fa1ba42ce80031aba2d2c6868df51be24a3411886030c3e17546ef436f854212d436081cf10b60a9408282fd0dd216742c2836f0d261c342298549289217d437c884f0fee13b4416977f1c3515262a48b271a92181c1b48d6c8a931a4c302882d0df2003c6da8e3910ae08c4bf844ed964e2f04303899086df1b0408282fd0dd21614001849f09da35ec5b68d311c7e08c4493833706dd13b6360810505fa1ba42ce85850006127c43683370a9213b46ba4549887e0802276cb631c56145471844e98b4e16cc2c284f1149a20b44ed445399ca20b469444479af631c4c648e3e8543073c22384530c1e511ca3e87e9000613a45a08d0317ae52846f18d8f04620cd4359864b054217e465844e98e1a073c360844708a6041417e86e90b4e183ca23947d0fd2000c5a58d0d1b3237d46f882310d66180c32582a117be32e427485f888a7183ca23947d09da1c346258d031bc6114c6c744ed8c1e511ca3e80031bd231546868d991bea09e427686b30a922f7a1c6d32d0719111e22381cf0d82216c08282fd0dd2169c2c286930c1e511ca3e87e90006192c150870d06ee1c9c300890915a61d22300c27f1602329c3008cc08e9324241ec8e708e4f26bc58a8c8b175a57bcacb46978bfe26422e4d3a70a99152619a838d265a3d9a229c2790d66589a223c1cf0c1e511ca3e87e900060ca42238b1f16f62db459d86b309da192c1508adb161608d43cc838c888f073c36080030652041417e86e90b4e1614307944728fa1fa42e4864b0542111c69c8e4d19a62fdc7cd9732888f183c32586170bca1b0437485a70b0a1fa400184b7093e180c34b989f06860d64a8b8367088e152426f8807101e4c5c3ef84530cb61c1c19dc33b2755172625b85c88bf307c43939732854b1fa434f860b054a1efc4a642a18d82158c15088be87b317fc00741db8d824bfc23b95ae839f03ec24f81cf03b60f64a5685f906421a4c37c88550fb61c34636810908ae10fc70f43d983b603ec4d841db839e1b040ed86f50ac622620edc0fb0006362426e8d4307b20bf45bf80a703b60d24ad385812061076e0018e4906b20cac0ed43d981f6000c6fc84dd2b5a31f408483d922120d244b743d9836639220e7c6c101f6127c4d586f50642158c44c870d18da37945b4869512d2042442a87db0f160f6422b83670cc662dc0e787492b1d239e13b88e691330c8400186c101f6392463e8df916fe04244d9834906a6543444c84ef13760cf466d92ff123a11f44d291309377450c12f91449367000c6fc81091c9206cc277910904be442a4d5c0fb135626c6a9694ad0e1a34f45b449ab800603ec6a18e491bf2260e2c08159076e38d2453c8a712b925be6fc810909ae16048a1485b80060ca23a4c6132afd05d613c81750e921d449a0885b2add229ec27884e910f0cfc5d9486d9a4e13944d88d26854b09f434f8a4b054a52523ffc5a72e0e13c2300c60706d117262d384f1142a2ab446c8a43150e05acbe5862507922a622c3cd23066233122c0cd43066a2ffa2beca950e1a2afa262cd9d1e6503ee2e480fb0c620d44c74844c85b7088415240fb81f61724318800305b50dd60a3830c85f70124453429f8afa192207dc5c90b0e0d1c1aa835101f65ddc14f84dd089a12dc17d847d0586221a07dc5c9068e0d541a880fb053f4e74226829f096a12dc35240fb8b92161c1a38355089a12d436084d705f611cc23e80fb06190bee169848111a10b6e2c084c4853f4e74024844d096a1b0425b82db0ffe0a7c33794e901760bec010812112fe0dd431b860085870b0c18645878b920d1c1a885870ba34e7406045878a1225ba07dc5c92e1a113426b96af0ba223dc31b85870ebe1b8407d886c92df17241a3835509ae25846d489830a2e497a468d08f12de47240c290d2898b01b426248b983324242203c8d11e290cee197833b080d0e1e1c388b8933f480c8168171227d171e2e3899e9317176c2f683f892872dac38f8d528b9317242264739a0be09548bf42ef844a0a92132c265212a46240c891d484cb0994840818522e109960bf817d20d5021604282ef04ca062439c406f82da01ba2e4c00309ae1722470c15f11c124a600184d691fb0c5c1a148c193163cc4779819b1e41172645285c891330384b8445c98b92113241dc0f52b31172647e86c10b9211dc02588c10dca0d64370950d2cde5b3c4b283f08b931b0447e88c10dca0d6425b81b901ba250c2e486e102ca259418d8473107624a43898da88b93226431e85c89183000c46048fd86921b044a1856329c61a62256c4ad11f902160ab808487b70a1c1ed4249874e0922414c20f105106ee16f81ba90d703844354247848e25024d4c1491d31151609a85448483089412049858c5a5292395c6751309122601384888c5318a439541d9841e07624d2d11b04863f4a4d0d1b5240e0654974499fa15e418c0c9907a932b1c4c3858de8931f0c641ac498b9316060c0c78efe93173df40c08f1293131cec4504983831a) (q (ReplayFast.packedGroup 6 0x377250bd3a7314528463848d689417370c3878dc4817302e49914985aff24e7c4c24a058d7a54aa500d33f0a99129e2d3827d094e1bba4fec86310c26024a4e49fbaed20b722c7c58f109127e600183ca93ef1b4c36a92ba90231afc34f95d4851b204414643eb816602b41f683eb0c1e27d604883f48f871f0c92d45f58bea192a4f7d25f242605bc81e49e99dc23caa1c6c335071a4c9a235c70b1a590c2e7978ecb02e639fa148c29106163fec0b68fc8851b44047fc8171239d08ee282861d02de11aa0e6c23b051a073238dc0410e3517962ee85e50c892766970863d254d2736191871493970ee425f40b5878202d24e3c31f06510a6e23691ae81430a6c05049c1894a47440d09164937b15142ae910690f726ec881444381160d9c22140fd81fa5d6a253c22303c1128625084a6830f061c43d44a79a9e129c6b445158a2a42f48da8191240d145628a9087032641ba4ddd051032e43a236fc6df23b249240c9918c935726ac4d0819320e126ce388870d170126c62d585a90101247648e9249123a47640cb90989357065c4d049a5934a032c0638fe6934b41ec0688fac924f062c0cb91da8537249c14d49a1a17e48240c891b6933748748e481931341262e2ce98fa93071b0c45f496f8d861bac33782d8929b0efc3984937826604e48704935926a0604c5f4935a412062c8444927924e1c948bc818f22d912960ca819b2309128625284a11ab5061e0c3818102fa46c20c3d203030e45ca493c18102fa46da36fd1b30dbd247648e920502fe42ea48ec1810316421248cc56b20b5235685f91b7030a493243ed4ab16d5076e0ed88d487972dac38783ca89db13b443e97fa92131c245fa48e18d864bfa468cc710e1631b214dc29b23b92316855919b030a48a2461c33d0ab122fe08295ce80af00c402b88c2842f04fc10b46958d261a4434a8c4c87b30be437742f78c0e0f620e1c5f32d32070a17ac2f705ea020245dc337067e2eda218c70916d50c0648c8431231d09fe180827e8a431484289851b24c91486986852124cd22b61e4947f3099226639484ce8fff16c43ff4887a28a4afc14b927e90db42740ce9190905b1464974480f9e223cbc0bf8ea2900f48248a281712065201631694fa884b1cec058809108491f8686d930512211f7e4c584272fed1f76796816f1cf91f063f0918e8f1b1e3484d47bfa286481c0b8903085f7619c38482fa8f331b14b0547218e42442c802817123b91d2619b888688db11b43a4825304ae3eca3a4c9351f6d11b623681710e4f1c9c129825720f11c9e83e825523d111b6236912104aa415a390c72121f205bc7e9472182e605b47f945f58c5617d2300cccf05ca31c22fcc6132c1117d61d18e5289a71c4426945d58bc217646d186448a934724be9921c8a2b065c0ce917689d313a43ee44ed89da061c0c290bc89db46d40c5906e89d313a40c3817d240d13a68bb8181236911e61d283ab25e1035606a923501a2400a06ac0d5019e407221ac14d2ffd0e8e1e0864c85f70afc66742a18c1e0a820e7c003039e022c33f853d0d820bec1d184351536289cc6d8a8d09be17fc1b889db31c228044cd8a66886b0bec25a81cf096e17842ec84e0874710d419095ad039e0bec360866b07461ba4c7585d9096e12d426b8f6d1e7a3b2438682972842253c7d289eb2892142221ac2fb039e17842ec84b7096a10d432543a38dca570a17dc2fb039e19fc33c853d0cd61b0407d83210e4256b41d18de518da563c0848eae8747073c17d83212b5a22b4386889885f712d40e7963101f60bec6f2853d1c76022c1b88d7909ae210a17dc1cf115a073c26b83291eb20bf47b68213011600dc22f84ef1f4a11f423c850904f63ba4b1f8f8f07fe04c41d187c10415073e00181cf096e12d417d84e786aa0d1c4f58453809601243d4830c85f70bec07d8de51c3e392427d982516d1111e024804f05a50bee00184d705f6073c25b84b5088e11f41aa89eb00921ea427c4447839e0bec26b84b7096a0d544f5804b00922342220c43f30750da6869817f24390bee00181cf06d212dc36084b5068e110406f82fb29d202ec337823d063d110607d81cf06aa0d1c1b484d70dea1b042b1844108fa4bfc2ac84f92e1a0cf49114441839e0d541a384d709de25821b4c369039e12dc25a843586aa0d1c4f5804b0092006400d816106190da600180fb100a03ec38689831a850cb62ff836885ff09e447042a58bba179432542a1884e192a13fc2ff0101083613c949c83b709fc13c8c08839f073c32681db065a12d436081cf0542114c15283210b0a1c346a98b4118963784b9e98a283b7073c326832d0d26114c25a86c1039e0a8415283810006137419087e90ac612dc36680fb093e16142ce86e10dca57640ed870d09d203141b78855313e1f6c21a8109041910d6635882d1861083621a912f226e452c872845722aa08340218131087e0eac273939716b238744238e96865b073c32684b50d82073c1508453054a000c26e83210fd212dc37095d903b60cb46ae8b4b18aa37c405381d7201a627cad397550e7613e2196c2a10dc2076c25a86c1039e114c15283212bb21b942ce85b30b0a0e0400184dd0fd2158c223832d18722bd463d8c7718220cf428a432d821244bc8a59155226e446410780d90756148c220910908fa) (ReplayFast.packedGroup 6 0x7168218a6b2431061e045836710865d52047c3a90646023c0c385eb0d020ea40e2831f068e17842ec846c838b19cc340853f0a8636f418c970d2dca4c141ac831d3115023e04783230751023e38a87c50752171c0c387b707de160c37a808f07da0c7c315866f038a39d417193e52a1a0d5472942e38b8e061c3db83ef0b060ea43e2808f063e19bc0e293f710fa2a5c39d83f306a2134c53281b3021226ec17147c587520d041a483470e2a0fce2e387b7030e0fcc39d8a9d152e21f448484d314ca06cc08490fc8f6f13742e34601ab4e02ccbbb98c48b8f0ea42c181870dea1cec2e385090e2a183c316977328f9171ead380b3016201d4010823d27ee048427c458387520c8c38a81872eaa5c340ddd47d0a11061e0c3868103760ea42f5831f0bc21764191834708db192c38a430186020adc15a8fdb22ce05bc8bf430186020ae4808922b02de47a20c3c1870f6d0c068c28fdd02de45b2147d8c323f1061e0dd83a90602061c1aa846d0292043c14787c488db0ea40dd8301030e0d5430085c70646160c23645c782862aacc4b812088db5434ad198c712124e6c2364583830e0d542c18ae11b71160e0c3835507520c8c0dd83010c0218b4a8693e503760ea4c6386f512124e6c23697f50832177c1b1831f0cee160a236c46d0b8d180655593f6830f0ea419183010c02061c1a884968f8b2aac18f418786020d641d481bb0dea1f1c9a595ad061a1b7c42881870c862c0c28e8b6b0da61f1492047c787520c8c180890903760cfc1484601837622849a584e886030ea41918341062e0d141a483470602125e3e38508860318c40dd83a90dea2284bbd8a512696084c28483ff2b5a2a3c27c830100860ac420c98dd0c162dac3008a6713a62a2218ec9fb05ad06ee18e83a9064606ec26c808b06ce125c38a41bb962e4f94a86835506a661547d48f5903763db258bd64d0f0f1e1c79549cd800e58340fe47b5ac1a1ed218ec31d0f6f27341d4431d87520c7419186f50f6e2adc26c4ab5a5060a5c8ad4a6796d6299c3c98e9701a65862533d3030dae4b223dbc7b706a60d54a86989907520c64191974503c2242419f8ab48f6f0ea4191871507520c8c26b964d063223dc3db83512e16293c5818a67162b5a5c27647b786b2193443e98dd02a65c6a21bc7b7086d1d0e31c8742813319043218098898f4304263924e96231b4c36b92c095372a6c9324b0d843e62821b1c64d06c6192a582c6d7027e4db2581c6d71d392bdeb53970895df18ac2dd42e7b08e02641734ae788062ee2173c027047d09ae173826a95af03bcbd843a995ae0d441d44ab78f2a14224a2c38b09310ea61e58ad706aa25141d4816515ae0a341948ab70bf22024379860d10a20d1c283847d06192ade0b286d716d614743c7494595ae0d5413880b30c1e1cec0568ae306521bccb4c897b0a122514123962a87532b5c137934b068e2b9c2838509156e1ed4ad683a895db5fe41e6939f10092b9e56b83290c1a1bcc1a3827130b64d2c0b295ad128a58ac428830c95c718b428448b18b8e18f44584ae18c9a0a9406e807700f2142428394492aee182c73b4ad795ae0f2a56ec16516d60a2436b921895af1424365832895ab135c4504ad380ea044a568c3490a292b36006830c888b056c0ac8d22879711141e54ac780420442561c4d713d12b060918127004e03dcaf4492789ae14521d4c39507511c5e493909a892f5fe428444338d8212544de8497009e10cc38b4abda28a05cc9264aa5876250a42554909954a24245b54a5998ce377452c8b608d775304baa457d8d7615f255dd6f913be1bba2fcc5f91cdd2ade336867b0cea19fc9c44ab5955e06fc4d98aea95631b04b7d84988de312c437845238f1e14742918e6e955f49f4952824320612aae2ef934c955318b44d6864a954b1c443868c00954340bc951824324f525160018944953b192c326862b281d2a6e0b79042953315d4c7d4a978226044454ac0752d952a4e3608a74951f463c7ef816f22ed0aee86f911f057644d2545c68309311ed636487b4927f0104545455d888624fc3ef45458a8a1572546c17321c12a2e12b826a940712540278a02937b199c3368496909b2dac38f8a21144a1cca3c9c3b1074a4bf2200c84d08021014864455d8aba26f409990d88bf317e47e7816f21e917e60b9816d1fdd168e25b84b50101157e2d1855e838b1e4c0e285f8950708940f04a7b83e24482399c3b10e6529d608981112b5a1d6a255c3b1095529ce0718ccd07d929be0eb8603049d29ae0b8915a94d32d340538d5e94cf456c932817320852996386871118fd29869509273052e44c252fc7130e1a385a52dc70d18f92966714935b1ae5295605880b32eee607c012802300f201dc326862b2ebe16ea528d23523e605bc80e4a4fa26e48f40b99024949b228418c9222884b18b439d917d08492926015839a8d7b1af47844a47909236ea520cd890e1e362a51fc8592a750fee30783fa9097042422044cd84625e443b487f72682212a0bdc3c7099a05ea51cc6a32b0e39d2519c70f1c0128be35686d08ca760fc59944cd8ca61332516c6b509e64ed2515c281028928a6b6282d28ec71d8cbc34a2797fe1c3c600427f820a09fc3754a1d8d5a1ad468c46618e12331a266c65f0cb21984c1984cc94371c247004a198e12)))) (q (q (ReplayFast.packedGroup 6 0x44059807700f2615428c80b50e76052c287808b006e14fc2a080ff1122208c77c82c500820e1c2888f431d2e3ec41ff83991e4a3b040b68f02870f004433986810a7e150c1938345063a180202dc05b05530d4c1aa80fe80f7052c008808b006e14f429f85b52c7a3fd45be942b1f2618dc7d1405b901e004402d990d01fe038c3b0807d00f6175422c40ff8022178429e85d90a7e192c2da889131cd016e29a80110bc214f42ec853f09b6016cb86864b0b6a224412f816480b717ac340805b31e20d440a282a880b70f5c05a814b0a1e004404583670bc214f42ec853f0c9616d44488b7d2c7a016c07f8511013a01840228aa31e6a3d42030c0110a7e14f42f085d90c9616d44488519011600dc03087d50872208a07fc67f0d0203fc1c341cf8a565c2209dc4b1039d04d609a813b1d6d0aa61948347063d088e10482071ea5016e339867f0cf214f433582230552016a28cc2111e4e036478d418790ee3dac794414b81160eac1d68f92816b59ecb344011830e00440a581cf0ce619ac1a980b50dd1091e7d28f950a323caa0c3c1870ce619ac2e786e905fa091a3c3cf2f2cb63b2a2e7c01102960f040c3814d097e00440a581ce848f56b4008c6730cd61bac00882fd2c510046339866b0dd6061c123807900ca0044a314247829619cc33598750dd5061e12381870f0d0b167448e8d02da3a0a123c00309ae052e0a58851048e5abcb3785cf0a563e941628ee88b9f214412396af0b9e022c1b385e90bb21edc1fc88de90ef04fc09e8f1c90a3173c0a588510f0e091c25889230bde5bac7d28ee51b3e3a7a428c0030b9e203e04583670bd21764c7b45cf81160d9c12384bb101e043401088510b9e2144123880f02965abc43b966f18860212428c14b048e203cb57966f096214ac428480f901e22940c3c18713d1251679f87051e7122960a5880f048e12c4045836701c2210c3cd8c4300423a7c7d297671b3d203e12384b1097212ec0a586730bc21764335852b1246203c6de87a92b8a18cc32588a512be2242452d8d71e5e3a8c0c28eea901f19cc12385e10962052c491852b0bb219acae28823114a191437483511e02635c40748a5848e12c433985e10cd612e425d85d9114a012c09186330042192cc7a80ac914b091c295814b0962214649186e7ab8a02122e7c0e10f35157602280431db1091e339866b0dd60d4c29a814b90a2091c0a58525128a1eda0a5c6730cd61bac2ae814b0b9e54f49bb455d8ce619ac123885101160d9c33f85d90f0e20242ae88de848f022c1b386730bc214f42ec866b0dce1494b1684bb0972210cb318c430c66091c3258f951f1e3a7c45284031a951b9e37385cf8bd6173c340866b0ce61bac1a2831e8dcf19ac33986e70bc21764b86864b12bf63d498245cf8cd6257c33985250dd60d44339866b12be149437385cf0bc2176432589bb31ea5bf405949bb92be19cc292953d0651257e0b285cf10a2022c1b38843188627a4786966f1d09173e42881650f6e1494404866b0ce6173a3dbc7b71e5525163c386730cd65abc429d69b0dd52146294866b0ce60d4c37545ef9e1a39ec0b88ec88b072dac38f8f5485f7006c2f740918b0602442ec82fb06aa178432547c78f8e36f4b3789e88f8f59bc3c347b792be3c3217dc08f0f6e14240478321064e02440b282fb2cde2b0a17dc2fb012219cc2f0867f0bb21f1c32285d5320625122f7c06702190bee0488ef10bde023c17d96b101160d9c33986810a7a17642a1814531d65464929807b05aa049a17dc0910ce617bc0478321064e17842ec96e70f8e1914c81962b05f62daa3e3d8f9012117be04885d90bc25062142c4d909f1024604882850de60d5438a85e30bb6192a24bc281270a17bc00342858122023c193834906aa0d4c28387c7092e03749f2950d30b61c5414295a3083a4f6c1b14497892e160a142d47b050a4e6a3e3c6c9117e121c9c2449781220d541a4808f06420c9c0b2849715c236e428a45c7ad8a16844ef4485854a55da173c62d2dfe192a0e1c48f090e24aa048c5c70122070c047832709ae023c19387150bb6137c28385092f36241c39d88528387160c04881c3156d02462e3808f064e02442ed85e309b23cb4787816f0e2a607c73e41bbacde13a2048c5c7011e06ec15382ab06420c9c04781050a0e142426c848526fe0b9c39d80b10e2a0244abb42e785ce5dea3e2c34306b1160e3db808e87e72b341ac41bb8b06023c19381bb068e5c34bbb873b09ae142438a8907061a123428341bb8b06023c19383f3011e0c9c38a81bb01665a9cc6e887c8f6f0c9c38a45ef8d8e5c840a24583811e4f242c145c799d2023a2c1c08f0642059445042e38e1a1c4466e41c3811e0414171873b03860a9c2f885e70bde1424aad850683870b8c2f785df0bce5dcc04781050386160c00683588b07023c171858303860fb639d830c8387179c2ef85ef2d3217c4190834503860fb22c1c2e30bce17bc2ef9699011e0c84c35446d82de40521f6c285047d0b8e2f385ef0bbe023c1f682ab05c611b4b7f835888db0b8c04783ed064259bc0b2830c87e7125c38a43ed811e0c840b2832705c60a4419f890885c7023c17183270e2a0d1c24b42e38bde023c190810505c6228415582a72ef6141c9bf82e7b1ba2b72171c5e70bde177c047832105cd) (q (ReplayFast.packedGroup 6 0x1a6c13b88752aae218c71887e70d7a53fc71542118c3608446e98cbf18ba10fc35b827713fa4d5a108c61b02b608444ce42a98a6a150415445438d860be4aa385428553137c2a382a90e1631946ff8d2300a60cdc2e685c11c410aa6aa9956d0e16161c1548cc48a8f137c38585470b061b0c17c86eb0d0e1a7c2c68dcf1a2e316c19b82fe8b1b056ca7793652ac5160ea9285590d6e549c98a855d8b8634222a3d5532ada230c15485588a870be441a83410dde0d642bc976108364e3cc6645418a6a1c2c12f4423802218b42ef85f1084514fe2ef85e70c8905ee0ae817a87e700441f9453d867e3002288c111022600a4288442385ce108a28ccb6118ce2fb48e089688a2301f41bc424185fa1bbca9e82fd0cee09040a244a1aeaa1282262c35905e20ca2254ca012e51129642b884f277a4c5c32c959c8943310c05880b3010a008403a8122893b17e436b828c89370cdc19f8bb488c359bc186990d0ba1116627f8d9a8887056c185443985020b62203cb1113ee4b9a202c3b508a21cfa1dcc83505f20d0437798c713150e1e13b895d03e208bc3bd4373867a2e5a1b0d59d26ae2e5a185d1d323ae0f747f142c59a46589c6d742a9855238b4691854d265a618a154d54d1a2e26bc0ad829f8c3e267213dccc91c0638c45f7953110e909d67eb918b07ba461a123c9192f19088e27d86b084230cf419f8ba0811b028404689c10e4a45b20f3ccfb085633b20f2c50109fe328a0e9c50109fe2f2a0c3c18f1381052e0a581870336063c0d19074830f052c49a91dd032e42720a5c14b030e22e48e841878306063483e414b926a493207fd807028903b655e9032816b19bc4ea409d82ae26aa030c0dd00c102360c184a480bf017c3b9408b85f224ba030c04d0ef9016e06687ee80a70cdc13a401180a60184046809d0022022c1b3805310850046029805b011603b47d4801110d603fc73d401180a602d473d8f9f01163b242288fa900221b4cba840ed80a6023402d82a901da616c76440ed80a602d473d808b01da014c7cf808b08a20aa402d80110ce619fc6a984a101223a6a09ec7091ab90236046805300c317842ec961d00c103fe076805300b65954008808b06ce14f4c8682af2c9263bc6c040ed87ba3e52046c05301160d9c0468843002214fc29e85b50c62143c029808b1f3e0eb405a8e7b1f2a0f7406984390fa2014c05a808b1f3e0eb402d803701fe1084b2a80ed1dd25c54c8682af1eda083c79e40ff80a63e7c0458ec90bde114409c80530cd6004429f853d0b6a60742878d571aaa356c6ae868b0bfe1be442b940701fe0e0c2df40ff80a63e7c02d808b1f1e0d6c1b9845f1dca118205ad5a700b50276008952901fd016e05a805b002214fc29e80532a5203fc7d48583013a091a07fc011320102d6029805b002214fc29e80b52c5e160a05ac0b500a63ea205ac05301160d9c421805b0022014cb178943029614fc29e85411e563e7c7ca8211027a02d4b6283bb27da117ca17969f1e9e088c42640b580a6022c02d801116d61c7c7958f9f027a3e3c1ee8e7b0ce619fc05a8dc9095212643f68dbd0f763c34b6d817f07fe571474f40b580a61f1c230405b80a6587402d808d0bc21764030c64500c1023600885e10a7a176429f990303c90186008853f0a7a16d402981871f51016e29b805384f60d54008827b06a2018402d80ff00a60234b1e8b6b0e262df41a3832312f6270c162408d802258f45b581d3068e25ecc6882c480c317a413d80ff0bc20044a1783bb083e19cc02d867f0926014c1aa83512cbe2daca21806080b7016c07f8053002219cc33f849b2cea0ee4b37849c80b702341aa808d01fe014c008808b0bc214f42ec8543053e016c32383270692079c4a280b50a8e38f214fc05300b60a7a162cf771e3d023613d80ff011a014c07f827b2e1a1cec4a088230f0e145c6d442a9802263f214fc5d90bc2191c0e9427b80a600442f0853d0bb214fc32585b51122150c0e9853d064e079c29f8e4100222df42da8e3d0e223b4cac78f4080f70c7c03d41d380221c5207fc053013b004404840619f421b5c7b7405380a6018404e84432b5a0c9c26d409d80c2014c07f809c830f5ed43b14135af6a290207fc5250a5602361a3808c816b3eac3828f7e813b018402985250a5602741ac94e3101102761a2808d86161c143d5406180a6149400886730cfe14fc2a08061029a59bc39d8761128201e4324882a80c317ac340806131e25ddcb86834706a2051426889c680c3014c292852b0d0214f42a180b506b2018435d808d0632239403dc1450651018602985250bc21764325805b112202d439d89410a56143c045853d00c2134403d8d4a80c31cec04583671f1214f426d83d701fe494c754809d2cc204d403040ff8022022c1b3853d0a7e5ed46478763080e3c6205ac05300b622442f085d90c9619cc292852b002219fc29f85430a820d1439d89412ed202d46de930500f20a7c41540b58bd61a0418f87491e3e3aec0b68efc80f7208c3c384050589016e00885e10a7a176429f81e480a70aa402d84d100a6643403d83272c9901eeb3780ff03a664742ae98f104f6061c29a84df0a1e004429e853f064e044c03e942f0baa58f403d8b7d14b2131421f83610c6e62b42c6405380b6014cc96880880a7134402997552eee) (ReplayFast.packedGroup 6 0x4404c459380225fd22c6c01129850fae00883ea859700441654587802220da2c1c0111305158e00887de8abb004445f4547802225922a1c0112d6515060088740839300440e4400d8022003228cc01110790ac600882b08953004439544a58022158a244c0112ee51186008989e889f0044511440b802212221f1c0112dfd0eb6008879487130044495438780225a92041c01101050dbe00896a2865b004439e42ff8022452217ac01126f10b86008875e858b0044ad742bd802221ba130c0110be50926008868483b731444b48b468357056cb944173850e0d0417a86c906b20b5416b811d0d490156008860f0a1a01541e687950c5a51f4402973914e61ee403140558022183c2868aed0c5a29cca3e405380aa136c0ed817300a638dc356870f0a6a38d426f85031b662fbc19f959d10ca21849d293290492179c3158e310356349c99b8b6283572fbc6d98ddf03563324190834127ee31a4b2694c5111909265f7988f30ee2d8a0d5c84716c505ce02a81db00a605cc29a84fb02b6140c0d588010e52502443384fb269e22ec383865d0d5a21ca0b9c05503b6014c22f85350a060c840ad84fb035620043a887fb0f161ff4287934f02e60cfc6008bd317be2e4456d868d07920424220986102f105ce9a7815b09f606ac39488670ff61f6c2a687070cb619443568dfb1b8a31fc60083c90491015602986c10d9a076c22f84db0a1e2fe429a82e102e6377c5408a8518d236cc084869b00aa23bc693833704f2542cb2996270f5a06bc0d8865b0fb61e2c164845711d662dc10797d880ab31a46ef810904c22fbc6d9862509be33249ab8863286a2194a0393a518d209dc19e80551c62153c12f827bab122d8a02ac97503e2161402a82bc84c31bd463482f911c220d41a082872df659bcb07835916c61ae471581d721f6444c0c0818b21d64ff4829417380a6076c26d853505c205cc26f8bf90d9a117c28788ef03561fec40087290fb65024433826104f6196c328865d0d661c0c1e482c51bee34345db824982120b241248440858b2e44c138c2684f722ecc264261a90233f20b9c53509be0b845fc86c10a1e056c0d587fd0e52219c0b9860f08de517c9a7935704c20f2413d86b317f62dec2c98e4c84f761343aa832b05f220d4bb098fb0ddd06aeb94955f1b3105ce008825f0c36056c37a84df0d82117c9ab826107925ca43fd88010fb61d5c13d865b0ca21acc38182c505f2238441a83410dde0d6408a966f091a5d849c7841b14e606ac0d388792146100c0b9902a858b0f240ad84df0d9a32e46088109059211045d08249875a0f2469580b706b60e240d587bb0fda092213dc15b2e521ff440b861b09be4d5c37a959d17420be414386ef2df6161435c8b9115b621245fb42618dea31146cc8cab2abe0be414387fd0dde5bec59d88170b0a1ae452341db83b6014c26d870b2f6a1c2429a860f09be140c108849b04f61a8453e8a791bba36c46928bed0c4a0564c17823526c2264405b8e93035e17143bb87cd0816103c12e8261074a081cb20427b911e342cc128b1c8423004437a82c51bba36c45f6827b198e0c845b085192b2e181c25286ed0786084213dc6b704f50b160ad82c50e52219c42c83210c7e52dc4ae8ad9001e0cfcb9c854d16f10b16b94955f1b2d076e26d81db00a50aa60ad985c83b71b0422f8bf905c20aa40b2853509be076c17c86ef016a1bac2c286870d3e0b14307945f05fe0cb41b7833702b23a4c430854d17d21a5c712436f9a3e2eac4d7895d067e1722196cc491a02375c5ea83370f2d0bfe0ad888f135e0bfcaaf87fd0e52501c433883f0a9a07acb3e42ff974e26bc678833f09510b16162870b18ca348c7138337114d0b160ad870b26ca520467c8d09065a34d20edc53509be1b341eb850f03b618c4307945f068625e448d82c502b6056460d8d0119122eac4d78461021229ea162d1d1240a480c0d781b11549076e17f81db0e16156435b82c486c31c2c6ed42ff82b61c2c2ac93650d6e618ca93855c855314d415482f9106a0d0437797610e16262c12f42a989be0b845fc82a90e16097c307846f28be0bfc1b78855109e1e2c98b83870c4a55141b086b319850e1e6d58c3d194a2ccc29c81d7089e3a3a17fcd8d17aa37646578847167d0aa626f82e117f2056c385825f0c1e11bca2f82a92abe1ca442c836e85531a54154815b0c4a5ca4394885910ce52dc9ab8afa8553328461d8d911792364c1c38b3084235ce431586a907c617ca029c0530a6a137c10882a91bbe380c71b86b516c62fbc313959d03d2218c69387db064200bc63442a98a6a084426f815b0552374c70c955f0d5a1ca4c208be48553056c26f86b524da1fec40087290fb65024433959d18022b6c5ef802f266e5e9c5c8421189be084450d84df0d6a2864384827b96c22fb48e095968423056c384827b304a2d5c1088ad884f72f746e88211867e2772029c01109b614d428680530c1e1fa4a3e862d28be29cc576405389b614d426f82a9042209ec17f8e031c6a31a4693861b00a50bfe13d88bb05fe189c30d8bfe85ff056c4ce8dd31a360bfc62e427baaa655b417e86ef0b0a150471a861b04f515062a0861b0c3e39522a0c15b067626746e98d1b0f9632fa108c5350a1a137c2a1832104be08446ef8e0318d2332430d843d0d6a))) (q (ReplayFast.packedGroup 6 0x35a2209c4131ace00e46b580030e1e35a2209cbbd007235ac20983271859104e01c8d6b04b6338459183350c1a4e542c28d4f306a358c02c8d69145e357a12dc039064635aa01cc03904b633842e885c913a22c8c3848d69106a2384b8f82371a9e0c84929966f1ac602ac2098c2c84b7174401c87091ad25c7c5de8d4f0d2e358a01cc70b1ace326435b85c913a200e4131827104de2ef412d959d0e12137c6b489671425096e3858d6719322c8c1178627067a21949d2825b03d607c42ea8d6480732ef43858d670c9a28442c285c90e16359c64c833d13a208dc01c859d0a66359426f95328bab3d8c50845d18e16359a2e4cd610b921c346b545c99ac2000c3888d688b7753d4268988f0d46244cbba864d0c565b1c1df80250b7601dc05645998c561664c4444c58c1a1bcca7a84d1311e1a8c2448912896f0cdcc1f44af92164ddc86d4441af6a289a108c1050d820bf4a9e86e9096e13c20c1c183221641440cc90e88307060c82d817f21f1060e0c68183209d02ae17a80ab02ce05ce25784b313d502ae0b386f705ea08442e48aab095e14943648441311e18ac2628287068205ccbb093f7063a4f3ca6280f5015600b2262c6c9311e178c25281650dee131436486f70ba2021423b855d0651174632686f70e76030c15080250e8e0d142e7ca2b06511726a3e84da8423059c17a84b3095e27ac29284590dee136c307947d0b921c242e784fb0dee08422e7c6f71b62140410845cd864256b22e4c16506860d64046814b290a52ca2adc1472c26130caa183c10bc9150629281668a3302ec16944f3a60a23e217ac4592f6a059c17a84590dee209c415852509b61464279808502ca5d141a084a1139a5c342a044f39056051c09196cb09e5146639d80c12eb25ce44c242f588b25ed40b3845905ea149428c454182a613ca28cc82b0dea1bdc26d841501820794a8d80850e126344a7188d489e75cec261842707824faa250c64d2d7e263a17ac1670a4a0bd222cc70b03a6059c25c84bb08920be436184b10dee116426d84a10dea0d04470883506b2150cac581230d4a1a7c9fb802901c659c403144a18e92128468b8315111d1286279815b133a27742e085cb26d62eca22cc44905f2074c0b384bb0962149422c834111c220d41ac958b0836052a22cc1d302ce12c46918dff17d61ad427f956a88931c2c01cc1d302ce12c401c855886cb10f44a483e10fca172ca6c4039893e0d9401c8dda86cb1adc1b28dff17c6549418a984305510d9624f843d121a2fac31383e0862b13ec27f8dfe85eb546c1a181650119074e0e9859d02ce12e425d864e830f19bc16a40a18d8604142a19322811b02840c3808c85c356342a341e589f611620e9c1670a4a12ec25c84b10fd227ac32782a52e4e161437086e50dba0d6428c82f50a8211244c78321062a0b841b287e32a86074c37382a083a70bdc34a86f910ae501c250872103a613fc0f2850112ea3682224c167097612e44f5864f0dca1f1417ac167097212ec4f5864f0dca1b741ac87e90a320d0417a84490502220c288d80705b1112637b832888831bdc26d438f93ce0e3c016400b8c163e742cc94490b52002a1b9c33f06e50f9697292d708a245121b5c46f00b214320f3c62f2a2257b41ca8d2f0892279a0bcd553135d003600686ea82cf014c0b385c903ce05942688327000611042888179185e20546b986ad071a2efa0bcc33702b20dac08482792a161eb43d887db0f161d3c475817905be027c0538b610d5a0afc017849d2c4e2bfc5348b330d92140c53a436b866e0564318893115d224b440a8c67266e029c30482312a261ab43d781b1035e4d243e4876f0b96189c1f2824d26560daca69451180060c9c30684d119c62c4c60d8d25014e1824084935b0d5a347c3518a550a22137cb9c8bab135e5674117853b10ca559c3b785cd19e511066808815189237740ac82790d5a4fa45ea41e78b9e056c27d955f0e52219c400940909a2000c22081e70d5a5674a408ba28883056c27d955f100250242208109290262f40018b1d0d5a611456544418ffa1f240ad94b9078e000c1938adf014e390c2ad8441183d173e26884fb02b6173c66f8b21266e1ec439482a90996196c2e594888b9f056c27d83c709961ca443388012812000ca408d0b0d5a56745d345cd849a098c36544418c1a1a8c2df8a551fde1144ac8436788820d9c36b8a388b930c8c02945c38a76188c39b45bfa79e5d14baf45b5acde0212288c511004e5d1408885b48a235824baf8511279e16d67e98fc103063efa0b3c16700a5079e6768d7309f6079a215cd350da231ca0b3c4d1064605940b341e78b6a2cbc4009409266d059e29a84df02ce1ab40f3842b0c4e1c3c3a48d591ae26004383442b8e1e2f0a0f3c6ad03ce189c38787490e0e21849e9842b1a464d245af442b878e4474ba684ca83cf1ab43878bb317b62fac36883271719059e26f800316fa059c5e28ced1ae616d440087292812219c743957282cf137c00181670bf6186c26f800303ce34940ac82350b7e38042818db1085602dc1e28f0527e116fe0f48b6083cf17ec26f83c702b6132c39488672b3a19649ae8d0b143a140c0f38cf719f5059e5da8bed066e0f1c0b345b59ab655846b944598a021162173d21b0dae47f2008c01105cd070e00881c28133) (q (ReplayFast.packedGroup 6 0x10e621c8a1485e71b0c179446f826211ba2d9c04d00961aac35b86b512fa295c17c82d9096216ca0f8c915157207c44c342f3809a012c17945e18092013cabb83c331c2278c29d861f0a9a218447695591135174e3848a0e8b9f00e44f18845139116ce027804b0cee2a2a21cc38515710bce17984388ac3013c026862b2e390996027804900960992200c401260112d6341867b05e212940a2435f8d8a18bc9ed954b2f9e087c1e084b509660d7c040944f083e037c15244b5896a547c0a3954b2e3618bcaa584b52a3e051c1ea86e1083e17b423044b5aa9612d409d971a896b19ec3178075083e0b4c2ee82bc86bf0f54aa593db043e18bc25894a529aa107c1af85dd095a51ec336856083cf12d40f345b189020b4a2d3c3ff018623ca211c7b9084515ee6298c67087e15ec3d88729055115ee633857b184a526c5c7457b98ce056c27d857b109e2e3c2d3886127a6557c62945a7864631fcace8651296e2bca2bdc4fb02b64f0cc6045418a4e15022bac6210eea1cd22b7c62b0989158e8fc91a9032242ca227c6f30c1a113a0c1c0852cde060a2a7c4fb319d120e2f084832a351516441953d0fd21292253c0030ba9128607a94d088df082415c8e7888a70ec409f872e886b5a9c09d9342882f28d42bd4391886a04ec1c84413adf6104a0fac56f082e07d2209c4130df6135a213c3bb153215d452443f38d821bac98d96f8862713fc62b4201804a1e6a05fc15d040202fc32d86630e525cac2e985cb06250d5e0db81b501010bbe18c84f882d305a432682ef096205a43608f4d0cda3d1c0b385e885df12c40b486ef06ae05a432642ad9b0a35345e386b3035105a60018168834f13ec0d34169896205a411b805282d3015425884b500961b0402784990d0610ec281859d02d227244f189d70d664a44195833d202625620b4c4b108de161425a84df00961b040278499087616740b4832b055a525c3fe8729102e219c2a68a31261e2a7a156ca6d14e2287c711854c82d3114c25884b50096013c55885270092012c1a687a90a29015615681690fd2015436086dd01b60bbc286853481b7183c316848928f9015615680db2dfa0154029837d8032019405640e586860fca02ac055055a05a42a787e901c20394293850306fa5dd43a683ea86fb169c9c887ff0fc6050c41940e580aa036c25a823680ab036c07287e900aa14d4177c2ad02d206d407085b10b666412072c60f0a9e036c296839f120e036c286852c81b70ab40b485b30b6212ec06d80e50dc21fa42f084b105de5b34319947d0a1a0214250816485df0ab40b485b30b6212ec06d84b131c214340f282ef0a560dee3d4854885df638428680db0f520212156d6fd0d9a0ab4177823702d2169c36696fd055a0bbc00f96c706aa0a82177c0530a6a0bec024865700961514c7083d70c62143c28687a908be0bba156c1690b4e244c2a787e909621b74370852b094a14944c281e505c21c82072c0e505590886a71872081cb0be41bd80e502d2169c110852b12250deec708067009a007c02580e50d8605a42d3860f05f2088416c89132d8e12c437082870502044c292856303ca1c82177c5f9154a1e3a072c2ad04fa0ab4026801b003e012402580e50d8605a42d387e909625afcb3882d9050e5ec4177852501090bbe30797750912623a156c1692dfa03942d982ad00a612c4b5f80750fd21b0c1b786e10b4e150c47085cf24a60bbc16c405380a614da156d6fd13e2259c02940e581ca08da00ac0152142114486840e581ca623c0b485a7003e09f429596c72ee909f617c822081cb1b0c0b485b10b6609f407282ad09625afc1a78830855b1b0caef827d82d21b8437182370443012c026896e82d308840b48236844f0094b5e41698c9a17940b483fb00ce01a40359906844319342f2816907f614dc25d84b9044201a4c8342218c9a05a429b84b90bca0fec30783f501c6259c110971306fa0094a3c416982d21bbc182822682d3183c322864d097612e4292852b04e2193c1378049003e0074c83842706fa09f40f08321068e05a40a542278c9a183c32282ad2dfa1bbc029822700d6007c00e990705fa109c253837c855b0d5ca534241803a007c035837b0b4e09f425386ef055a09022f4c6ef06ae14da2f0c32d2761176612e83c90ff21dda2eacb6b0e3e057a15fc2bf121d17468cb85428a5f059c297420b874a0f74b0b820a8a8f149c2928052896b012ca0a44138a8e0c96360850684b75aec4a384b50929057e5eb833f02be340ca508dd502b613ec12d8c4b064637a448198c1109d096e0af83211a05057e0af825b1bc9057e19286f710fa057c62581050826378c2ce86bf1dad104e30f84131b920cdc725886126525e245eb44138826057c62581050b931b042ccc13b0dd5104e0af82fd18950c966f4815f064e312a0afc15f1b9213fc35a838d17ad057e19b815f1bc61b1412d8de5064a37a45a0800316d60a4c2cc983f1bc10c96192815f1bc6096c6f2862b1442289437b887d295662bca028de11b1e2d046a08778864b057c6f1825b1bca1adc3568cb116d60be409d96e882bf3754359827902be13ec9f48bd684b718c44fc89948073104c6a380391ad6353c6af97cb1002502412d8c2d16460c9499b8ce084b700e46b585c904b6338435684131a8e09e4b1345c98006) (ReplayFast.packedGroup 6 0x90600a8458847f00542244237802a13820b3c01502cd08d600a82f483e3005413f41c7802a1e22057c0150abd020600a85a280df00544d8406b802a08da034c0151019019e00a8aa680cb005446d405b802a13c2027c0150c9d013600a8a0c809700549fa4049802a281a016c01512cd007e00a89e4803b0054016401b802a020200cd2df105a492a00ac019003a0054191857c8033007400c84d700060074048805a8033019c032801d03720124025801b003201a200ec01f0646007200fc01d009e117c0f8805b003600640b0806f0a6e016c0f8804f08be007400d801902c201bc032801f0092012c03584d1015e0de417d873f009a17e41da8451133101be033806b0a4a0bec26188a12dfa598a034c16109f10076035806700ca01a4c82805b003a14940f880670036043400d8019114208d40b0401d83e2016c00a801b00320124025801d04fa058c18684f90686165c12f404f8f5201240f8804b00b613e4037801d0a4a0c341958015009e071c28186c11562126421d823f141216cc9488a76847f1ea402481f100960d2a037c05b009207c402587a909f214940328019003e01ac26880af06f20bec2fc83b5080a01bc50f8443139d08d6024804b11420c6427641f180b6149c11f41c7802a17b452b405b888e016a0bbd2150c7a47d202dc04f0096016c24a82cd0032006c0b1804b009202141be82fb04c9016e027801900ca019c02580490036058c04281b90a3214ac0e3804b00920dea00ec0152f6a17dc55f401580ca013c00c801f009201ac02d81f1046a015405780150a5214aca27840106f227241468924802b007402d806703e208d40b4805504ba09341208a4b064206b414f815705ee1a5437c88590e9e05dc42b94070036043c02780490a4e513c039828d06aa19342c285cf014e22ac00a88a2853f019402d806703e208d400c8055015e097412683210036043c02780490a4e513c146826586920992146c1f1046a05a416642658092012c4d0809d12a609860ce917884bb013c0f8804900b60934293944f046a05a413e801b0032012c0b0834312f20b344d0424d80b608fe00c801b0092012c0b18ad0846b08d41a4805a846b09340f8805b047e149c2948235003a013c025833f0e12297497192d908ca46d2126c24d003908fe00e804f0092513c11f824d8e12243a11fc0190b4e174a11ac01d009e00640248709121e08d4a2785a7141d08d602d801d0e1217bc0f8804f0092140c2938595141d07c603380650372016e3d4805a83c30bbc276416b8312424202dc16b00b600740f0896d03e20154384898083e3016c0b581e112da0124025808509be00744ac8709130225ac1b5815b1cd21a444b941e18092012c0b5830d0656021426f801d009e078404880731522153443093290e46618c4d381f113b6628c190893883e307840258049010a638428441e18d6e0124025830d065600740f098e100aa174c3848a7f1d9a28f20f0c01d0092012c186832b03e2021426f8709009e07844f6807302d2178428641f1803a1c2402788d3116a01cc0b4815b11920a7c45741e18d6e137c0f084df003a23ec487815b1cd20dac348890083c3029c00e860500ce0194034806b2b3a08bc43288610ede1c8c130824d12ba056c1318a7f2e4e50ca0b5c70d0039016e02d93f700b6012402583170619016e02d816b0092012c186808509be0784384801c83c30cac2b08ab30a9a21849949789121d05ae00e86f705e60ca202dc01d02d61c2413e89be809b143c024804b010a09941da873f02b21494037878f061647644dc907500b6459200ec235064608fc56286ad046a245431388d9009a00740258069067e07c41a08561050e0b744188ab90cce1b241788a63129e07847258865102e501cc158aad0c165b742c2856708720d44a2441f1922a0cfc11f8ac50c4e013c00e898703e21e645318e4b10c61f9ca648a4283e3261c46c8065003202b448a804d0092012c0f88ab8847f23640328019015a012411a8915009e01340258073106a2ae44c381f183e2211c50a98e113e6029c7d98fdb03221ea47f24235846a000c48a804f00e62ae431186b3138a52245434235847e236411f89150652019400c80ad138a08d400d8049009605840ac83332f121ebc3b793a504c227ccc708a15016e09747d6907d04860d2483b9075055e01bc827426180ca0064056804d0092029cbc88fad04aa3f9211fc06700ca006c00c801d00921bcc3068327021e0584056823f051a158415f830711d226fc4d7822f067e1ab429d82611326140405b959d12a621941d493a52ace09744c682630b75098611798e10c5a263413086090786170c4d1872902b6153a183c307121e237448282790d5a187cb13934911e2137c2234307860e15ec31386ad291224ca183c3071566189c359948914fd0cbe38884a6860f013c02486ad071a137ca2781c6857f220444988d30c4e1ab4a4488b4851b0c9c033801b003205840878065009a012402580ad06720a34471833306860c341aa829a851b0c9c0328019015a0ce40348067060e006c0b0810f009a01241a1828d06aa0cbc14d82be851b0134025830105190ce60348067060e006c00c8161021e012402588e912aa05ac4df891f06720b9424e83490ac517be19f890e8bdb1c2c53145eb8e1a057a2f4d3d32c01))))) (q (q (q (ReplayFast.packedGroup 6 0x62c827908702be137422883ef20fd0c4e001830d08fa247443d815f08a21c5c26e83ef23a6065c849400d85fe1754183830d08fa2474247821d062621ec790800d02be137422883ef24850c4e189816d02fe415a189c2ff043a1754183830d08fa247424790f11dfe0c4c006c69d00190c4e0af84dd08a20fbc8ff430785fe0c1c450430b867a0cfc5cc43079252024217fc5d5000604ec1a9835505fe12346dc80e109ae1efcbc1824b12960714445976b0f26095c0cb8403042604fc38d8ff08607084c3b842ff8baa0bee001892685ef0a2477f42f58d82041417e859885e7090429942ef8fee4d04bd982ee859310fc16442ef887e5f9a16ed6f10f660f9a166c00710e20b5215fc4fb29d908ce27d831284531a34347868b189907aead6965502cd04f627d84ef1c3d01a60ad98ce805f013415f813d174600bc0348ba9009a0c9c5db86892a7e2eaa09ec02f009a600c3848bb6805f2e1409e8069175201345d581eb174a00bc3fd870f176618b45d3870906062edc2628ba2805f1f6c0348ba9005e01320f5cbab09be01a45d4804d0792056cb0087fb0fb600be0178ba6827b01a45d4813d09ea2eaa09ecb8500d22ea40268bab02ca2e9c0ad8109094656b487c4069827a2edc02686cd03d608cc5d28069057e18343659395045253cc412811f2c7501a65d584fb027a2edc1668bad09a22e8c0f58233174a18349ca858517562e9c43f8069175d0b36388804c8467013411982bf8e222eb2119c3ff03d604f45db8233027a2edcc0e8105170a53cc5d7866d0cce2e9c379804d0d9a2b2c9ad8ba3098a15bc2dd8165135e09cc32083550b121e42119c04d174e1a342688ba317560f1427b97cb087e55543fd8baf0fb61e2c1938b8502120d9c16441eb809a1c3c5d9413d8e1201365da8003176e0afc5d382dd176605a402a806b175208d45d1843d009a016409e81f704662eba026cba705ba2ecc0b48ba9087a13fc0018bb700d62e941ef82ef17260be402689af070a528cc3e832b059a07ac1ac42ef87c2127c16642dd80061c2c5db42cd82d201ac09e42bf976a000c5db870d17590a7e3c681a321b509ceb3784a50226044424c807d29c108fe49085b5122108de281849283fb557c26583c700e507e6364855c827b08d429b407380e61c2c3878d5d0006356a039c1f919be01cc6ab861f027a000c6ad86af2912074a0fcc323027b35740fc8d59027a35740398d5702d201ac6a7824103fa337c06d8c970c3e21d44329407177635640398d5712ea16140fb41fd827a35640b48d4f00e6355c19b84ff0a9a21849949789177504f62f58d5c80e735640fe80731ab604f4615862b0c1a2c8400997390c8a098c6aa85850b720c8c66f407180e218ac11b41fd9ab207f41938d5c83fb01cc0fcc7091ab501ce0fc807301b6337a0fcc5691aba16742f5806b047e07de035864d0a6e07ae138826f005901ce2b48d5d00e65aec5258d550d2214e47b181eb164208c4386815f02d2353c0268c97066207dc5dd404d8b3a0be402641f78c4e1ad4a138e910922502423393cc83a7074c0fe81f683a707f46ef836103fa377c0fc81d3109e09cc305829e83a72cfc0fe821b1a024d04b9981d3195d07e60fe81f8853f25746eb427380aa05a40fe821b1a02136c0b295a1066e056490e92070a1a0d1ca2441fd83fa1bcc10d8d010d5a1c44387815f1bb60c9c3068c49167e09e419b9627307e36346eb862d0d964e54a7980692e7216a400a83e307a507e60fc8ddc84372f5431383230642377c624833f0e12377410d8ddb0e1a057c0b480551b8e354450b8e4a84370c8c3858dde83fb000c6ee41f98e12377a0e9cddf17aa0cd4313836103a63124529940910d21c247258ddd02d2371a0e9cddf06c20c2408287091bba2fe4361953d0fd2174403581d3094a05944c484f883cf140c08f81e683ef17ac6ef411f8a06047a0e3c6ad2b3a56c436d411f872a0d7a06dc0db03ee06dc21a82f90dde20d410d81f70dea1b0c14396fb0d7263cc2b881f901b615e400181b711c259bc07080dd09ae047cb7c8ee5047208b208fc5090a0e047c0e341f7906a2384b3780db02860d0414381fd00fe07dc10f83d902763b9425f831f11f214ac29485e7047a02ec1e981e5045907f647080db028620d417c86c306820a1c139831f318e179c0fe80af082e0f62139c1430d8636e401686ef015e217a10dc2f90682238406d828701c63b9409d96e9106a01ac361950d10bd038e18f83551555036e470883505f21b0c1a083590436036c14f83d90276038c1388a3500e62b02071c29f06820be41ec813b01b62384190883506b2086c20d8273005a038c15f85252b16052a15fd34b2b162282139c34105f20a7c1ec813b106a0d6410d934304e50a7e06d88e10dea0a7c09d82ff02450a7e17c834106b220d406d828d043609cc37a86c3050e0be4b7d86b9106a0d041ac80db051a15e420d88e106424d2c00198f301c607e42b882bf01ea071c14f42bf80a62b5214fc0532df62064ac5428d84e2016a06dc83505f20d041ac821b11c21b0c03a814730420ee4b74885e80c70eb406d842300c5005600a854084ff00542974053802a014a13ec01506ad099600a844e84bb00542a340ab802a02aa108c0150421093600a838e801700540054173802a05ca0e9c01503a5) (ReplayFast.packedGroup 6 0x35490991db006e486428f80611fe2033cb379177008a2b4c05e404587fe10649078465041500dead68060802303a41a28045002203ac048803700c259bc55884190a110116008820501d6024402b803715360184b378119025601f403a814908ca07540224149b1ba056c6fe412ba7061baa075c20501ab0184b37888880af0814030867501d21f7433381610022222401cc325012100de03082050fba12940a68011006e011423f89ca806f081403084a901d21f74252866702c20464008977b006e117c2348507121500de4f7839102920eac1fe8037026203ac02187dd094a05f4801889701a600e423780fb08f6053c485812b2c95004610287dd00c259bc0088537094a015c23d888880af0794286890a80230814030966f0022140c4444011840a004420c853280230814008977b00c21f74b378119026227bc1ff80430a1e01141d2805708ca2a6c06a817d2ef6400c01880d3112e5dc409583e881ab05342ef85d7077a5cc42084057874a0814030966f023204c4075804301d20cac0be815b20062914069846f029e04ac5f08ea52ee21dac5a64045a4b605bc81c4011840a14cc10280110a6e081403087dd094a11ec2864011840a5dec3ee80e9002209b447e82b08023081429b83ff0a1e08143ee80e900c2129416786c30d8e1b24168814f02320114104813104a627bc1368419083a00442c38479057a294406a85bd0c7a015c74b426d840a14ca129c14d2e75081603081ef81ba5b44210412b841e235c09540e980c203a4818816f249659540748061206205bc92582af021e0d5455781bb82b215920a7c46d2459052692a816f206d03a607481bb00c104ae913816f201904667ef816f231d042e1e0873081d30184074810b03260d4c8d6410b821e0374c2d870505be052408c810b2bf2064c0ad81591336349429486d7238d043e06e814906425b44087411982b6056419e8c8881d359bc030c8a101ba01841a487bf032601fc0a180e905665b4409040e99142018406e83552f060d4cbb583490f7e064c03f81430372143c10980e9038a1b5c09f82ed0f461e9c3e987f51116210425583ff08be207a074c8a100c203741a487bf032601fc0a181b90a52066c116407fa1ca05c47ef406181d243dc7f88251114203741aa835306925e0cbb587bf0256018490f83c1077e07140fd83fd111611441ee807280c3228406e8ff121ee094407483552f060d4cbb583490f7e04ac1d0807f023245dc09b80d1006218e436a936d2926094c02391eb00c2252a095c1370426034400d812b23c620a4121879d0f461d943c2882104da47ac31c828e8257086411291eb243e094c31c86d526d9046645083490f7e010c08c81a10459046687b88a11fe20d4cbb5813706aa5e0c068811904a200c4294888b040a071208cc0e91f022282074d0f71fe20944450812b0286053c8bb976b008603a40f781190e8a0bac1aa83032f050bae4508151038a0ec490941ef914205440e2814322ee01f422f846308ca48740f7894a851f1cc490f42518202027c4508349067a1efa102c21308a61b5ca3a41ff813e0404450811515a1007e00f97e083630ad41288767040906162a98c6e82c30b2ca9c410d844a155cb82402bae2200ac54c40ef804224f2051d14521f2064c87340058012028c00280ef03623fea077c0092a7200140ff8185021a03bc56b816101263eda0ffcfdd0363043456b40c5818a06c40c4818d1fba1cec83341b191aa1cec81940c5a49a46147fd819f0e764242002c0a32a720024366803103fe010c17596af036249340029249033e04cc2319091018a0a3cb4d923a836300c40d881af03122354972969b257e0bec17b82132e164a9a17dc3b125c10bde021830f26410316b7080c529d10bae0049539014607fc02180310d9a0becb4d8301000a48ec09896af24920bdc14796e127e6045c3d1964d05260baa147c20f051e4892180c03125be5abcb4d92bd03621b3497183b12c9a0a4c15784c1041e49f217dd6af2d36104a0ffd185236a5a6cb57841301de46dc0c6906701260584086c3212c99028eb9b8008801b4afc0cf90b280131754001800909ae481a004c00d05f60a44a9c81ff0012643491d400985f6003414883132a7207fc7fd82f7000a1754366810d014600243f89185061a030405d841900424914b4187010dbd0bde0699246814746140988ffb00620c3414882af2b5a1b7c14782f70146235c1808b0085ef001402196e108be11940898111248a01f40148396851f082446b922a83ff05f40b78fdc801346140049224821b003417d82910baa01d4a9c807702b20bdc1b7810d02261afc01382fd064207fc147830119150a9e33b82a70b190bee00685d500060becb3795a5028606e406e83070662135c97442fb8d9a0bec06e985b037261d4b84812b133e04a402183331f92408c817803307620d5480b821301b20c3c47a4333808600c40b880d3228244d41aa83b12252524c109830f822e5b82094d0e102e23f72006c1290e7654349f2830f02860bfc199800d0a0d04a639d833302960c340068127152a04a2199d53913520c32198c19920ae0c5e0b88fb685ef1bd417b4313aa720234c2d80dd05ff26840c5c18b03320654833418ba0fa067c8b6418184265b82006c2ff061a11f448e83070baa003400183130302)) (q (ReplayFast.packedGroup 6 0x13fc5a6409f8e1215ea017c1b5036e0d54037864c802f0c9c02080730646074c8df94f301ae0d540178017014a15ea017c2051691005e193804100e6185419180d706920d4c0f681d302b6059437f94f3002e34140eb802f119e03a492990eb052a4782017c32329e6005c68281d7008201cc8df8d0b0c2a035c1a4835303da074c0ad81650dfe08043b6802f013e5dac1728c8501d2494c8f14017808201cc19194f3237e074c0b2984b04f21eb400b82010415005ec2587ad0f161ebc3b7881704f208c451d8a371bde180c0eb81bb136e2124992945d002e52341288103075e524a06bd4f3064e010403991bf064607b40b288a1013e035c2bd8b491bde06ec68540d7864e0c8ca79804100e646fc0e980d7014a083c58784fb0d5a0e34567420f83ae082e68284fb0d5a0e345ec40a5982e1c442ea80a50d5a522430b84c481af0c9c191816503da228404f94f303a6056c06b8c1715ca31341188603049e1da49a09723170d035ea798327008201cc8df832303a6056c1058b0f01ae1eb4c148ace81af2c3c13c800f01ae202c3c582990daa1b3c2a585c12911082e193832302ca07b4450809f29e6010403991bf03a6035c1058d050462612c13c87af0f5a1dbc3c5824f05321704367948884170c8c0b281ed1142027c0208073037600bc3b6880b0b1e2124c158d090b0a16444d7402f94de08bc01742058e2217542dd80a48403202c3c588490daa005a0f6c327008201cc30a86ff0cce46fc3799655094a14dc0f641fbacaa083a0f6c5d5011e1482020c3230081077619395ad0a6d01061938165000601040d981ad07ae175400084f9269620740588533118e14da0ddc23130961cb453740a58e1e31445a38ded096e3422020c201041664b4a7980a7001e029404f803107ae0c9c0018355037618c41a983492caa07740b797832ed61efc4f081fb0082084c12b81ed16920db413541bb840a2d1c1aa8229064606ea114d1f30c7a484a102c355000653cc00783d7064e0dc4b2a81fb2f060e04aeb81c511521d0c102921e84170c8c100809f064e082c00088a1041f4d2c27c420ba9e6080404f83d72f320dfc44f420187ae080410590032eaa05648ed420b8612569c0b281591fe108061eb83270416080410795a706aa407431e903c841f400cc4a863d24bd082ea7983d7313a1834104900306460d24095903084135ddc059981f0c9a01e403b8aee840b056c5af420186460c9ca798b1b1846200c69a41ddabae19320c3c161020a57ac17a81868183030431682bc830f0bf408287e90d860a040c385d10a2107560ea92e10a264b720eac51d0a2e4b920c3c6c30a8905563d8872903f9018e031835504e209bc0aa892882ff057417740d381a6082a0bec6c104b505be000824a817f19bc153405989ca02fa005c0590015049600a84d681af08a440d405f81ae017a040c081157501ee010840a80c705f41a8806302de09bc001834702fe061c238814709ce0a3409283bd0a7e009c07b8a4b03c601ea0c3c355068e13b40c3817f04e20d54a7488a0830f0d1c0be835506a2232cbbb873b06ea183c27383bd2eea506a0bfc34702fa0d540b780632d5e20bc274417d86aa09c4137816f06a205543f486ef068e190432198dd02fa0ddc2448005244505f61aa83510dde6374321864104e209bc0b78155068e1fa4244830b000a29320aac02d0133059c29b406386a209bc138808104221fa41aa86ef00b6018c04c964d02aa046c0b14063800609c4108832906aa0d1c137827101021bbc02d86412dd202d4b7d86c128c208440b487e900060c7c075817d02fe23fc20c8063091a0a120bfc35503ba09cc291830682fb02d418f823d318e1b043ad8a9309ae09340ef822c82df0d1cb8f80b902c3036c42d414f8c1e0fd20a4c97f0ab104be1718431199d04ae19b8119867e00ba088c7130e163912079c0af0ddd03c615d80f122420ae487040f1856e0ad486e40eb999a0faa032c0650a5903a6333818681ab201c36b849a819f056c0ac8d24805300a447740bd8972015a03ec0010a29015e2d686ee808b0c9c54b403980023c3c750803902fe3cb201cc6f30dea23bc7508039008a06647d340398dea00e2022c6f30dea23bc33885e30bb619a402281971ef10116294834d069e1bac32597b480731c34144403786ba0802014c70b0889000639d806103de0002008c6d70fe5000600880612cde45dc7f891db00520a4c15782ab23c647ec01b8001113a0acc909820f019e04bc02180311e1e1e941d88044800300dc008806100520aac8fd82af23c6083c14991db1e1e59bc8bb8ff1242600e40008045a432129410780cf025e010c01887a5074a0ecc907921f08fe109a01cc011006e018401482ab23f60abc8f191db2cde45dc0978043056600e401180272af602ea01cc0112426476c7f8803127163354528921f10ba090c1d9943e806f00440308029055647ec15791e305263fc48ed8f0f2cde45dc097804323d60ae401b9219094a484c01c83a1074a0eac907920d08fe0d74b5082528073083c06780310f4900de8bb91eb0572083c7f891db019e04bc00092130762245c9fd91f280033fc48ed80cf22ee0ffc000920f08322222014c061158e0184088801100c23c3c01480f301e2035401b8045241a14dc0488039070e1ae4b7640458022) (q (ReplayFast.packedGroup 6 0x13ec0aa9480801f000c04a8323001e347c0ae832316260c9c05685bb03a6306c9ad8ce2801f022435680950082003c99b940910d21c3c3bc8e271b5618341394041866e05fc04480950e1e0104100832302ca228414880150dfa0d1c110832703a6140405494490ca630f2020c003011205fc387832302ca01141048077307e010410e8b25040a2d7a104c32302ca000c1008077064e010410e8c65185e08161a385ba80ef0c8c001809509a2059c059977703a601dc10283270151081630685f48403077419381ea82ff022404a82090a560c9c1008041040a0c8c1fe817e84130d24191808902ca0c9c1a9820916260cdc15d420980060254095816506a60d5404484072bb20a5403482bd23f24a7422282430c1a16ec1049022857b059403486d7240a2a8422285bb2b4d0a5620395d9052a1b5c93d42bb82b215fa14ad2752bb2101a117d51b0d86150a054ce271a461114054417f9ade30bc59284b719c5019629982a500ca17920bdd793258505760348d22814f52e41544095864e05fca7981eb002a134435186110646025404485bf088a624c058815d2e8205ec27d81091ae22d7c0538fbe82bb1c84295815c82f72bc430c8c3718ca314411883372e5d025635194f30c2213442df81eb002a00bc04a8535289219341e085ab312602c4061872101ce006c25981e4814b13fc27d80a4826b140427d8db281a716bc13e40698e1e1c2c04480691c32186c71b815b0a7a2672034c70f011218c409a870b089a186c034817b1b8a0a5471b84fb045e3514190857b02b61c4c22f86c9310e140c72b8a75136a557c08487fd0ff620048ab94070fb61d4431b82c92b06034c41c422fa69207a43598bb11c3105ee38780890e1638dc0ad8501052a17f4600833f04ce08bc314865f0bb104d638780890c621c2c66e833d0d6e186c71b815b09f61c1c43093d32abe26d2034c70f01121c2c0348d450c6204d430d829502f638da034c70f01121c2c03484fb1c6d01a638780890c6204d414a80a7064215ec3858e3702b601a440087512b0626d215ac3411a890ac6a628000855f10dcb5b42ab83122a32153c1a10f810986250968704fd027604e82ff04c2422214ec195033241ba14cc00121350a563858b808193032493080cd21390a3e23b81f8851b0be4a5d41fb89ae06ee197808882ff1c3c044415d86a60b9a054cc650f3e2d7a044c0890646000c193857b0de6033c0ae84d116d6023c0bf81bb04f208c40fd80a903a507ee2bd827906221ec43a787290f5a1f6c27181fb1b2e1054a7b41fb8d36042421f829c8377342c22d8d2482ff000c044815d09a22dac193857b16c2116c5a4415d86460c9c0b28003019e15ec00b810921ee00040fd408986460574044800319da0c9c0018d0b008234940678165002a15ec0f5828c82bb0224001832309aa01046764089811205740018b6082bb05740448003014e0c9c0e9857b04620c24067950e82bb02240018d728113000c04483270c221a8ca7984d50af600540f5817f037601cc0ae85bf051b042427d90f88377000c193857b04621a8c308800307ce05ec26687af0c2e098c216863500262df20bfc327000615ec5a48b2f087e16dc16e4089864e06ec14680030af609e40bf87d705920224597428d846206ec21f8003064e15ec45b82dd1b0106ee0018def2ea22d2419381bb0af5086639391e704b241ea0f1c1e304ae29820f1d0b720b60a5c85541c183820864c038e4703c50a26c1b8a2a850b12c413f4273815a5122138c6dd094909be254885284db089400d401d847a007202dc05b0c9909ae05685ba84d3032c1098268824b0594191812484d3095c134418b831606840d1819b20b9099636495b305ad096e0d181a120dd07fe843819f22ed064609f813722b501fe0b781ff032201fa0ffcff121ee07fc8bb4253a5d2067c85e424f8e4e47ba126d1c925360ae496842418a560902125d7b51415091ebc6856b209a062412342339c2e1c3470441df852e090c57841738c1e0fe2056c06306aa08cc1a381df012205cc12580ad029a5ac416140ad86aa077c11980ad04960d1c04a8b151141092e04a824a83bf02540ef824bae1600020efc24b015a08cc04a826f04e20d54126814d146a0b4c0ef890b19d212ba126c0ad068e025413883550f1a488c0d187e0849702541aa8532815b09c404a823304965c341aa80ad084a244429981de815b09c4bbb80ad07a2183c04a8233004a018c048817307ea59c4b9c839f120e1432125c14d0ec108ce1aa80630466024404a85368467025403183550a6214842ea4095812a08cc0b2832309ad02561aa8063044e02541a3814a812b08cc13880bb27f6008c010809504ca135a119c34706aa059c0b9823500c6089c13782332e1a5a4cb8596af06a2092cc96824d06424dbc0768247067e4ce45ef424d8652125c19d936f01d9092ea0b841502ca0c8c26d4233829602342ad93fa844f0054048420f80c60d62105d7370916263a102d5a72d7a18544fa4201a9e60f3c1139670801b00348d441f787625b820f6c06b02d207dcb5f80988207000c02a84da814b079426f81ed062a02940818e030de60c8c19384151a1e074c1198159046229a4a8741ed83da040c11141ed800628ca081c1030e160c52081c23909be035c0358a1a81af08d429940a589f6) (ReplayFast.packedGroup 6 0x2bd2067c00316d903360018b7e8197000c6fc40c78006136203fc0030d51014e0a8810a808b000c4778709019d00e600184da806f505c01c40358006140c022803702d2014c01a825d0e12031c5f68bd103560ac439484ed0a2a219c0b2807f0d920a1cc3840c78006140c01b8053015a00d412e82b10aa213b428a81652e8a193466a821f06a61ed203fd545173d014e1a48003006a140c12e82b101a500de0018045006a140c12e97b509621b0402980c7036a06dc1a98ab10dde1bac1dd80af27060e649e7803700fd031e001804504ba140cbda84b100a600d406c4053ab4614da026d6eb0001012e00084f8808b000c022804d0656012c0568169006a137c0298c01067a22ec5d082872ec21b2418e862b1c8e623c5fb8bc72aaa2f7a029c33f00890136001833f17dd0116001804b015a05a401a850304ba137c02680451c6e2fbc31286ad0e0e2194a03864d054a1614063860f311e0fec1fa85e30c5657141df8e3112ea332436480cb00a6507c01787d88197000c364804b015a137c02281691c6e1ab432685850c4a1c1c4309329006a127c2948473094a074c0fc868d18d2071ca85810905be349c4c783b4818f000c02580ad09be01340228bef02d238dc356864d0b0a189438388650f9e205c05b80350a0609746ba83c5081e0e0c06385290562034c2ca40c78006014c0178e2b261e074a026c00302b6012c0b4850304ba137c9a7804d2abe0ac440087292812219c9ab87070cba1ab46e28c0119ba02dcab982b521790136001804b02d2140c26f8d991bf62f7c356959d10c24f4c0d5404b8006140c26f804d093e11cc258847b136a01a41258b7d0d1a38d41e4815b109631f41c4804a809b000c01a850301960334095804d008a349c63482792c4e1adc3598cc902aa38c2026c0030a06137c06580cd11de04e430d804d19fa311419b948904f2196c264404d8006140c26f80cd11de04ac09c861b006a0574a44800311de031c366804c82bb000c1e4865b0d6e1acc2678801281252044d78c9502ab0be41ec896f156220442bc41398006370c6a1948107921894a4487b10cb62262095c00300d2092c5be8e351a8618943569488819b000c066812b00d2056c71a412b8006033401a88e102b62fbc0228e3506e63324aa28865274a09ea066c003006a140c12e80cd0d8202640d681b5036e0d4c55886ef0dd64c6c1dd80af073200949e780372dc60ab490988bd2419036627680d3a9c613e2066c0030a0601a41258b7d0d5a2ffc063c003018d032e001850317f201a41258b7d1c6a056c3568441018f06a40d680528097000c3568d43066e22b44b88bfe806b59bc01a40478e122fb201ac003091a11f412e845f0a1e011c0ab800112a200d48649059219e00cc0b68139074e0a64865835521620d4c06c812b216900d60018047006a0114246847d04ba117c0ab800112a2143c29b835500964bf48a892fb255600cc09c8793019a18f41a98349258e4b64109893e8097100c0659302808f000c246847d04ba011c90792fd22a220ec07a803302721f0ca68946d06a60acc4a890c9258e4bec1aa80cd0dae1e4ca4992aa808f000c23e850304ba011c02580d30a6e484c9819155107612841d3803302720d5481e82b3255a0d4c06392c90dae524a069c00304ba14dc90996eb2195012e0018035008a11f4281825d080614dc1aa804b045218f4b7590b08097000c12e847d0a6e00d4022804b0e12000c0d686ad03522fba025c003006a012c71a81691c6d012e001825d08fa14dc0d68035022a137c02581a50ea61c8cbda802f12ba38a2025c11509be05a40e98bf9034a31943a981090e95011600185031b661c2c3848daf02d236c201ac003091a11f4281825d0a1e00d4ae2883b01a6050c0708355008a056c90c9087241e43dc90991f3045200cc09c8fb104060854025921e8197455495683a7019600cc09c8353259204ae36b8180808b000c0698355006a20ec28195c5091a11f412e845f0a1e056c90c9087241e484c114920d074e0334201804481a7000c23e8052817b0f240d387530eae4f4c43484cf0cb6613201ac00308fa014c1a98003006a123423e825d02b65dac1aa8001111625440e297831fe243dc4d287930dae084c12888f4806b000c1aa848d08fa121c08a850304ba117c0ab81652dd612840e182b3058a0d4c06d834101d2583c0348035255a4c0c96f90cb2592115412b8b04806b10a44a88035035a137c4668793017a4b3494192b10d4e4b8c8218191048609a205ec50f017a1ccc0c88139226d02f60018069035a557c3548801005e1d5c1258b7d034a100c36b92c6812b000c58580950e162c1a054c0bd01a502565648627012a2c0457f833f01522c2402a816915f22bf45168afa8153000c3848b0a812b000c3868b0a8113000c277943c80ef486c8ae817120890106ba2816301ea280a00ec2a30169005e0a3822e8027631c00e831e801f086412740038376004c00b800f06460c9c0448003012a13ec0ad807700d2010468440778d5a557c3fd87db0e1e10ac35680772aaa30da03bc1090da2258c6754013802e0224356800f064602b4009861709f6056c095870710c24f4c0fe4017801e0c8c193816500ee000c268801702b610fc87b80a7021201a41358c2280ef0c9c0f5965503b901161ad82ae8083)))) (q (q (ReplayFast.packedGroup 6 0x22400480052e1a04945264089815a016c048806300ca036c0a4833d068e0d5438981b304be492a032c10b0e261c340b4406380b60224045805b09be0d441a3835504c6018c069820f00ca094c17a850680cb08c419b984b0f5e50243b7886928ba1534032871302221954101406580ca19540c840638116028403181dc8143033c38980cc81170d441a3835501161c343858b6b041e2da2045c3370e1a1c2c5b58355068e0d441078d3f0115026e38498b881131b34048405b815a026c1a8834706aa016c04483cb01420304ac540a18d86052c46085d1083603a2044c09b00b602841aa951b03f6148202dc0a101360d441a383550796023402d95f9264602d416d960704a65c2c83282470efe0a5c28d88c480b7052402d81b3232213ac04487190465028605680df01360d1c1aa80a10246562c077814a8143037c1a38355011a0f2cb8681130142031407682ab230a5c2c0b540a181be0d541a3808d0796505c04d80a102c20c2a050c32101420dda089d41706a20d1c05f93772bf20c841bb8004821711ac0d540df815a0f2c060c35106aa0d1c107806c81370d441a383550216026c089812b011a050408e811b0182083c36085c90ada0fcc37780b52df2503434f815f05460e4c1f2801306ed03065b583550296037c46083cb01820c2c32184068257044c1aa810b068e026c0a580df06a2175416380808227042c09d85d4821707ec1aa85210276034a04dc0ad068e0d541e5813b03f6026a078c0f528d9034e05683ca813f014c016813b15ed02566288c65038a265c611408b8bd6032a032c54d1c810186069870d15d5016e0a481170485014e01695aa809b1c340dd4049a41243e48fe91ed23ca11d48448137036100b6026805b005a0c5402680610a5600dc02486e1002e06dc029802d0972016c294835302a209342ac834901150126016806100b614ac024804d0a520194361831511860d0c97440659dc604e2016c1b700c200b4366852b0092013401b81cf0a520d541a981511152014c45986e1044a072403292b3234a06540b291f280cb18f48e1928125324b243c08131057206f40f9826703b10186295804906a60d54026805b02a2130c1e088a902ca11148f991fb1b4a487a02dc04d06aa054403583a30985013602d80490a5214ac0268165000216c40ff404d896201a429580490a52013412584010e9212041a4817c80b714ac0248165096214a4017807f000200dc0ff847709060114165829d243901261aa8353013e0c842958529036e0124258805b00c2042c0328a8300a61bd48af92d1250a0a5c089802f00fe120c126809501e2301cc12812a822701a4bda81c48217193498892d11b4a4aca04fc151022501860a881130092016c25883550dea06dc1a980610c9a00bc029807f0906027c27d80f18cc2080204fc32109f6086c04f8109069203c2030c0490962018202dc04909620d540db85290a560d4c0a88341050e1b2416a810b0c9a016c030c4fb033d016e326824f067e4ba2024c349036e012414384f30092036c1a48353039e0c841aa81b70a5214ac0a8805b1dca001c085960f0c9a22a40e68b7d25664b4436a928722c6077c8254049869214a4295835506a6569403092e925a20124326845d0ab20adc8e440498a5614a40e7804902a20d540db805b04d61b8436e82e084d70f040a884c280c314a4295815106aa06dc0e7804900b64f3c0e683c104fa580c0f2806105a61694b6241cd8c9a22a418a4065836e05441e0873104fa08940e640618a5214ac0a88355036e073c024805b279e07940308069062901860db806504ba550a02dc22d03ca016c034831500c22aa202dc05b07e20c52024c3490dea06dc29493052d7a1cec66698c7004a008402481e52b4a14a404e425d815a06d42e3864c84a709ac12e41138642044a02bc6ef0f42015c136417d84a646d204dc09b0d8205f4bbe89bd04dd05f69a5956d2a71026e0af82ad04e61b041f982f9060a52eca32817d0f72184c04d8040855b1b044b08093008109ce139925c854708e46d484ad09260e2ca4741858c9a0614325426b8e2609aa14ec299210e066c85e42998346066490341ff8a920a740ff4295852a476c84d819924cd0a564ad836885235bcc14082f105ae59bc9298a2a81ff01ac17940b9820a1b0c7a280ff0b3602e207fc2f105025b9cb79966f01fd09e6ad1834911e50966691827918c9036637a85030829027e04f80d884830904c5541cf839e06dc9a1404985a626b402498b0839f5ac40e79737069201f20cfc0692f6a05720b5c19f02d506c612c81b084f70f040a9801a84e7063c4ff400380065efa09ac0030269044600181108467000c119426b8006296a014c003005109a600188ee8293000c0a4425d80062342125c0030495088e001822284af000c484412f800604ba128c00314c9093e00184408487000c52f422f800626ca110c00309a508660018580842b000c4ab4209800625fa102c0032ab9080e0018e3e8403000c66441fd80062fba0f5c003172107760018b80838f000c72441c5800631f20e1c00317bd06ee0018ba08357000c69841a9800638320d3c0031c2d06960018cda8323000c72741818006370a0bfc00317fd05a60018d4282bb000c71a41558006395209cc003065104ae0018c1081b3000c63440d38006) (q (ReplayFast.packedGroup 6 0x35606388a080ef3b9401696bd0316063c12280d500ed063e016818b1dca063618f85e70bbe0d5405fc069017d062e06d956d0271061e8a290f9032e416a0b6c3db063e179c2f8841f19a1021e0c7808720ce06348c2409d8316027205bc0b711a9032628985d481831284c4b94d0814f18ec05340b7910a21b204dc105051e120a015c22f0136033a011c139004600ac05b8319069207ec11f40b782720c641a480b7030607ac08481c2816f0c641a480ab047d00ae28084fb1799008e1a48139068e02dc4c78183004613ec0c38c3c8047060c39080c9017a073c015923704aa48bc66a940f00460304058402b806606cc0d7816d0f0647d48fe8255042647b4752802b242102de28080b704f2416c18c81cfa13a05b484441cd8e620444c7d41c987421cc20e3c6ef033b01a405e417d82fa096c869819d23910716146806883830614ac541bd853e488a08ec11d2989063e043818f0346417a0dcc6e500d106c605f8029030a037c78941a7815604d20d2c23b0179067e02187bc8323142401a850c830f04240e94185850a01a20c0c11d0a1105fe056811a8007097400140a18c620282032c63100c905e631882c0815b02b400140c18182000a06cc0d9000505d60c2800281ff03fc001414f829e000a0b9c1ed000505be0b9800282d707040014169841e000a081c103000505860c38002805f00bc00140298c6200a2071c0e30005017602e800280e301c4001405580aa000a0afc485000502ae055800282bb0844001400b8016000a0adc36300050556571800282a32aac00140eb81d6000a037c06f00050526abb800282830a94001413d8542000a09dc3a3000501b6318806c80d701ac0014137b11e000a027c04f000504ae723800282471054001411f875a000a028c63100a10476a248002823751f400141158fd2000a089c5a1000504462cf80028217167400140ef8c5a000a074c62b0005033630780028197182c00140bf8c96000a05ec64d000502560568094814f13f4263409580d2000a023c04703f9021e0d0816a810319d425a405f8cfa02fa02ec0ad0c990166115827a8083017402f400380b2000c44a808100823422040c0030e122df406d8559067a016427d80410006056c384870d31822df40af884f0102000c0208bf903b50206020833d00b2373c4ee8bda80b3074c020c04100b2029c2ac833d01d21ad404383150006032c040809526a61114691899d06ca187c05e40818102029c2ac80e9010e0c540668365093e02640d6815b01dd03361908c64819703a405385590d6a10f4043831500061a4c15f82772aae38b451f87eb29fe033471340a781d2000c08580a700b2036c6918259066e4d52053c003021603a421e8087062a1a4cbda80db29de029c2e285ff1846212c69a849f0195042e00197b506420414043808100061b0cab6824102ca00b425d80370a86012a074c087062a000c6ff870916fa03a42ac80db1a2e0cdc4bb8b5481d3021c6ff8315087e2f8c154933f27cd033629c85ff140902f624f8178810f000c05e843f09f61c245be80870d92020401a815b05522004a0480cd0526042453a90f901b60592066c003017a1c245be80870102036c5fc9481184502f606680590102021c06d8c651a46042405e40cd81022fe40cf40cb8d3e62aa043c0cb019a2d7c0408003010e635463240878006565c42a878b0102156413b98b711ce075c043840d1c4d0336065855900061a4c6d7954510c21c8ca5b8b5e8197016400180810ab22fe427d82bf304a2bc205ec003096200d413f81ad088a05d2040c00316d2387c09e982480b35ed400140418e1a000e00181c702ba056c02c833d0081016602c80030199016600181c702ba0cdc02c4041876e032a001c003064202045be815d02d21ab40bf86272911000e0408b7d038a1a3c0ae8003093e032c21f810908ae521c0854003822207140408b7d00061b24089815d006a09fc0ad8a7506a60d5496782e702ca5d1402083411506024c44381e302fd0206001811302ba0444258956d038a02040aa853b0d6602f42a6886301b6032c1068168817b02f400140818006020405ec0db04310206001811103ce060408884b10226057401a827f02b606b41a980bd022a1bc2001c111006a044400184b12a9e0714360811302ba09fc0db81b508660d4c53a808127421bbc0ad822508e9000e0d2811302ba04445be80030236140c19e811d04fe056c1a9811f010e03a208fd1fd06324afa08ec1110226057408f80cb02aa10fc2a6886127a6042a08dc181034a551443093d302ba032c21f810a822713ec0ae40cd819a0f2a088c17f0c4e069c27f86b5067e1c1c43093d3019610f4085c2a902b903be27f932f2a821d4c2e585e881d30c840e240df846a088a06ed18b04ea4624573905e81a71c2c38981a8809b013419b833f067a095c06681870615013619f8257066e0cf419f80cd030e0132066c14901b60192060c62b311d02ee05d81b9028607ec00081fe81770d2406e80e103f602ecb3781fe817707ec0b7822d03461efa05ac28b004e1b241ea831c81171204a8d408981ba5b44afa401381ba02ec012802100260a1ca684063800a0d62029c66f06b202d42e48052802f4c8c08282f5002e55b202dc6690b92141a002c06300b60d1c1aa8091015a019406d8149067a) (ReplayFast.packedGroup 6 0x44047834100261cec00b80c5091603b414182ab005624ecafe80cb0239004600c88e106420d040088353091601a4056801b0026089c01a804680370d0400b80930e76293400a80ab01da058c09a80b501bd004600c88e10682011419080190682001cb07850f11c2005c1aa96e5313206d401681b700d206740a08731129a0e840b780390036497421492e3037e004200cc341050e036c00c814306a60b3404f80312ec206dc1aa8069039a071a018c09f06420d0400b808f03aa175200cc0db003220ecb378341002e488c0b380f12d2611dc2598069058a01fc02e80ad01ce01ba00cc1fb01b60c841a08017011e00642ea4017809a005c03480db0061005e00b8051065602b4036835904fe02f40058059073a0474009883b01cd01b61958353036a02b4028800b06365d8400b806d094203d49c382d531f602f2036c32b00a2002cb729603279e00ee056817d007202f401796c70279005e00b805106561bd41908353001609fc01d806d038a004a036d69b06a20d4c39d81b9089500ee1a9827f02a6002cb4d8351065603a40958071026e1774baa803b298a01dc3ae841f020601fc05e8573010500ee01c81bc802f0cac01d80ad06b206d40db80170179017e250817c80770144005832b007606d401681b701e601a201dc35900da070401d405180be0cac02880ad06b200d400a804680a301a4195805f01b60054018805080bf017c06d806b00631c2c0184085805a0d4c05486ee80bf00d40c8805f2c064f3c0348003836e0d54001405f836a00d4293832b2ec2021409398d1032206dc01683550dea0c841a9842f00be1cecad38ccd1162047a02fd7610a4e01a4077817501c6017cbb586d7156902161aa832b050e0d4c0c68ee5139a001c10f88a9017901de078964d00ed01ee01a800a80ef0a9c86d405781b601a2028c17302d101261e683f70395011e29b96bf0179011604a835880875abc29b40038006057a01dd70b002500ce8d88189248d00c619f833d0375008e0b28022803f0594005401baeca05ec03940178226044400d4013810e02da007c31f0bbe179c2c9400b8046002c00783490139003e01195a3001e008c05d802d003d002e00983210176008c007806b008a002a009c0850046003c1aa813902a2005a007c0230692004c01183550016003c0cd8195007602ec01891a30c7a46c2018c139020a06d4016806903161182009c023017606dc005800f033606640428013013a59bc00b9057199a0c5a009c0850046002c007819b032a1cec009810f0251003e042800b001e02ec014804501fe09a2007c00f2cde002c0118013002e061c11e81712d7a3ef40cb9032802f5f1c060400f8016021404e873b001e008c0b881ef0145003e7f081932065002e01180bb005a06d40db8355010a003c04e873b002e0acc0c7813905260bc49918265000e00c40f28069001607bc1444031a3ea45e490d80971fe647f4099803101a2085c9ba81c92441005e00b8085001e02740f78022803f05fc1024017808e0214007809d0e76008c1aa80bb005a143c00b801f240a45b48788feb126e010c231803301a20d4c8fc899f04261b5c0fb401f8046003c023801f017600b40d0917506a645ac36b98d0808f008c1aa91f5010a003c04e873b1fe6034401880a322f204b405d802d2436482490a8353076247f41738213033d007e0118355017601ac0bb80bb0046003c042809d00d61cec1aa80170c7a1d649014017a35e06848b4400f8176021401181b7036a00b4b37801f001e04e41a980172b4a03042ef85f1199a011c377805707e62c341fc804900720a648434047804602140078139002e534407b818c802f021400781390046036c143818c801f007c01d966f017602140118355036a014417882811456005c034816b05aa003c9c386c9008e008427d807680a3008c01d966f0642041400f80bb010a0d5401695a529a2008407b832d00f61b141a981452d7a4dc40078979240a48248f791e923f2480483e8feb027e081c20483a70e35007e0118085002604e405d802d0a5a02ec01183530e7659bc0428355036a02245fc808d29a24e1c515829100721554017801f00a21412046c0bb01120414011803b2cde06dc01080f700f61464c1140898112008a042c349004500ee01180bb0cd2176c2f18671007600b41a3834d0dd602fa01dc6f500763df47898159023100ee37a8139017600ec0528bf9008900ee37a81390cfa19ec338802301763bfc0d081a31da23a2c0168f0b00763bec4bc82d50aaa568c05c8089046e126c54c86d91e2d00ee37a82f112f1008e0e180230bc623042ed83470dea06c405d4023817609fc01d814b010a022c01181388117051c082809b011a120a011c03b0296060c080808501760d04a8d808b01360b4c1a28185004502361688542807702ec13f803b0b9a00ecb3780c3011a1cec05d834704fe035c13881a481af0534034813b0985030e05d827f007659bc0468139095207e41a1403b8e76035c06180bb027209fc04d808d11421c841a380390076048c0d340c381ae1cec05d81cf04fe12040b6834706824ec44508021007200ec06c80c2839f035c39d808d01760d1c4508721007200ec06c81a681af1cec05d80d704461c8205dc0bb03f6070e0008294831f1bd49fb83410bbe179c04685930139))) (q (ReplayFast.packedGroup 5 0x3962011c50700150076104811701a5004607081f0800f0074003801100450076003801b0642007a00dc00d0271001e00d809f000e062c04840078036027c0c58069002204e400d809f031600d400a801d06920d4c1aa80bd028200bc00396b12bea28ac0138c6e800f001c9f681910002052200ec01102c9006e008813905e20074022801b002a14dc00d8347003a004409c82f105020a4c01a8015056601a409d80bd0282130c413882b028e0534515816b021a0b640a786c70166056c33288a111ee293c409871d01de07d4a548213005606bc098873901b900ae2c582e90f4a1e8c0209250803b006c0088139006a00540b0818b01720d1c00e80370b05007607e84a90d31006e002809101b60be4361813906b2016c08282812a7a022c12482d90102601c32a9252802f024400f4013820a0074124400f8e160282006c34900075d84004800d001e0d4c0018355002e027c190820b0dde5b9454181fb037e2abc030400f80360024008800f0012004c004801b0642082c39d80090056006c00b8283149a0494076863d006500ae001800d00360c840048011002e05a4a5d848b00261ceca628a4d0236031a009c013024a078200dc0030009003604a8321001200344c7801b00120044c4594e880370034001800900220244009800fa976263a006c00900221284001801706420d4cc4c9603011e00342bb812f00620424172822116d5000e00d800f0012004401a84bd00060d54b8584ec80070044004801b006a12f400780170642000c03a81b726ee293439d8575007e00ac053805c805706dc03c88cb31165b24033400386420044004801b006a12f400794e909da002498294e90036003c016989906a6071c00b802d006a4f3c0c8800300d20214b63804924ba041c039401b8036003c299401b8012580c004800f0022017a007c0090022005413093cf001e06dc982801b007606dc01681b506aa005c03489d906a61bbc05796fb2efa28a40f2401b8012580c007c00900220054130801704fe004cb57873b01da037c142818500720254066811c801300240078019802a002a007c07d001201ec0089539002e569410e40098642002c047800f015a00241a9805301c500260058321001e02b40478017002200240b481d12d9202f2007c005002e004400481b30642002c04798c70dea00641a9950d00a60c7c007823d11624e6cb5e95390536085200cc06303a25b2430e401180224fdc02b80ad02a1004600c88e106420d0400b8011011e006c1aa96e531320d4c003960f013e00ac55080310192221a018c57b04a23bba00dc01911c201a4008834100c602b400c88e10642) (q (ReplayFast.packedGroup 4 0x1d402780090dc2026400b80b1018e008409081e0802f00440058013000201d40048079009e1b8404c80ad001b03340c04009802a04e400483450002004400585c9001a0154283400d800e004403a8001022a118400a813900120d142e48079009e042c056800b0e7602c4012839b02be142c081800c802b00040088115015a002c009873b000e041419080e480270004ad380e100aa006c0ae8506802300441a4801b0642005c003800b006a0054ad2807c8023001c0088099002614cc07c804a8027089c005400f801e00640fd800e80230244005400f800e54e4006c007009601f40068342800300040078015000e0044a9c801d00960004007801106aa005400e800d00250076b9b8042802300440028165002300040078015002200341aa8013805208a2008c001001e005400380990d32228407c834707d9003e00f800b000b0c64001400180d207ec00e800103f60074016800f000a228417a801a800b0074005802d01f61b040039539321a5bec02d8013000a006c015400f805a03ec360800f27ca004400d400f83f60074007800505ea2a5c013976c805b0074011402b807a003c013c2670429007600e831902720bd430d870b0e2606a40d581e9019d00760028157000e000c09c82fd041201940bc82f506b2618c00e81ad0472) (ReplayFast.packedGroup 2 0x302ca0002001c0050003001c008800f0002000c03581031141000e00080ad001600340088009000604e417a80228013001c007834901a9001e008800b0002045400380b301d601540aa4007802a04e400080110016004c39d800700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38355 : (runProg 6 (evenMask 217) (s38355,get4 s38355 0) p38355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h86 h87 h94 h96 h104 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z6788,(R u1 Z5 1)⟩,⟨(R Z968 u87 87),Z4528,Z7363,(R Z968 u87 87)⟩,⟨Z1982,(R Z5310 u87 87),Z1982,Z1982⟩,⟨(R u53 Z2759 53),(R Z5793 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4124 u86 86) u87 87),Z6925,(R u68 Z174 68)⟩,⟨(R u121 Z1265 121),(R Z4641 u109 109),(R (R Z7553 u46 46) u104 104),(R u121 Z1265 121)⟩,⟨Z2224,Z5419,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6022,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R Z4232 u87 87),Z7071,Z440⟩,⟨Z1436,(R Z5095 u86 86),(R Z7827 u46 46),Z1436⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5543 u106 106) u109 109),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6262,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4360,Z7190,(R u15 Z708 15)⟩,⟨(R Z1764 u106 106),(R Z5190 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z5695,Z2663,Z2663⟩,⟨Z3546,(R Z6606 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,Z6827,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4561 u106 106),Z7395,(R u68 Z1008 68)⟩,⟨(R Z2025 u104 104),Z5335,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2818 53),(R Z5820 u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z236 14),(R Z4147 u86 86),Z6946,(R u14 Z236 14)⟩,⟨(R Z1314 u30 30),Z4678,Z7640,(R Z1314 u30 30)⟩,⟨Z2243,(R Z5454 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z6088 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4265,Z7098,(R Z540 u79 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5128 u86 86) u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u64 Z2473 64),(R Z5561 u109 109),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3325,Z6316,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z724 15),(R Z4390 u109 109),Z7224,(R u15 Z724 15)⟩,⟨Z1818,(R Z5220 u87 87),Z1818,Z1818⟩,⟨Z2699,Z5720,Z2699,Z2699⟩,⟨Z3583,Z6678,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R Z6872 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R Z4582 u106 106),Z7442,Z1082⟩,⟨(R u57 Z2091 57),Z5367,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2892,Z5843,Z2892,Z2892⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4168 u86 86),Z7007,(R (R Z332 u79 79) u87 87)⟩,⟨Z1367,Z4721,Z7703,Z1367⟩,⟨(R Z2291 u106 106),(R Z5481 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),Z6142,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4294,Z7140,(R u68 Z574 68)⟩,⟨(R u96 Z1580 96),(R (R Z5150 u86 86) u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5581,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,Z6394,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),Z4413,Z7275,(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z5251 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z5747,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,Z6733,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,Z6903,(R u4 Z158 4)⟩,⟨Z1155,Z4614,(R Z7476 u104 104),Z1155⟩,⟨Z2194,(R Z5391 u109 109),Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z5962,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4194 u87 87),Z7044,(R u68 Z371 68)⟩,⟨Z1396,(R Z5076 u86 86),(R Z7784 u104 104),Z1396⟩,⟨Z2402,Z5523,Z2402,Z2402⟩,⟨Z3092,Z6202,Z3092,Z3092⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4329 u106 106),(R Z7168 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5169 u86 86) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z5673,Z2611,Z2611⟩,⟨Z3493,Z6498,Z3493,Z3493⟩⟩,⟨⟨(R Z911 u86 86),Z4494,Z7309,(R Z911 u86 86)⟩,⟨(R Z1946 u46 46),(R (R Z5277 u87 87) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),(R Z5768 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3715,Z6761,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z6794,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4540,Z7367,(R u4 Z978 4)⟩,⟨Z1995,(R Z5319 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z5798,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4128 u86 86),Z6929,(R u1 Z182 1)⟩,⟨(R u121 Z1276 121),Z4649,Z7569,(R u121 Z1276 121)⟩,⟨Z2230,(R Z5423 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z6038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4239 u87 87),(R Z7078 u46 46),(R u14 Z459 14)⟩,⟨Z1447,(R Z5099 u86 86),(R (R Z7838 u46 46) u104 104),Z1447⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5547 u106 106),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6274,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4373,Z7195,(R u15 Z712 15)⟩,⟨Z1789,(R (R Z5200 u87 87) u109 109),Z1789,Z1789⟩,⟨Z2668,Z5703,Z2668,Z2668⟩,⟨Z3563,Z6622,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z6848,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z4565 u106 106),Z7408,(R u68 Z1015 68)⟩,⟨Z2032,Z5352,Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R Z5825 u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,(R (R Z4151 u86 86) u106 106),Z6952,Z251⟩,⟨(R u94 Z1325 94),Z4685,(R Z7663 u46 46),(R u94 Z1325 94)⟩,⟨Z2264,Z5460,Z2264,Z2264⟩,⟨(R Z2998 u106 106),Z6102,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4273 u106 106),Z7109,(R Z545 u79 79)⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R Z5132 u86 86),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨Z2487,Z5566,Z2487,Z2487⟩,⟨Z3337,Z6330,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z729 15),Z4397,Z7239,(R u15 Z729 15)⟩,⟨(R u4 Z1828 4),(R Z5226 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,(R Z5725 u109 109),Z2704,Z2704⟩,⟨Z3589,(R Z6694 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R Z6879 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u30 30),Z4597,Z7456,(R Z1098 u30 30)⟩,⟨(R u121 Z2125 121),(R (R Z5374 u106 106) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2908 u104 104),Z5848,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4172 u86 86),(R Z7018 u46 46),(R u4 Z339 4)⟩,⟨Z1378,(R (R Z5058 u86 86) u87 87),(R (R Z7719 u46 46) u104 104),Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5486 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z3041 121),(R Z6154 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4302,Z7145,(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5154 u86 86) u106 106),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2581,Z5656,Z2581,Z2581⟩,⟨Z3451,Z6422,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),Z4472,(R Z7287 u46 46),(R u65 Z851 65)⟩,⟨(R u53 Z1885 53),(R (R Z5258 u87 87) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),(R Z5754 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,Z6739,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,Z6909,(R u68 Z162 68)⟩,⟨(R Z1203 u32 32),(R Z4625 u109 109),(R Z7484 u46 46),(R Z1203 u32 32)⟩,⟨Z2207,(R Z5395 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z5978,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4200 u87 87),Z7053,(R u1 Z389 1)⟩,⟨(R Z1415 u32 32),(R (R Z5080 u86 86) u109 109),(R Z7791 u46 46),(R Z1415 u32 32)⟩,⟨(R u63 Z2407 63),Z5527,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R Z3100 u128 128),(R Z6218 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4338 u109 109),Z7176,(R (R Z650 u78 78) u109 109)⟩,⟨Z1720,(R Z5174 u86 86),Z1720,Z1720⟩,⟨Z2635,Z5677,Z2635,Z2635⟩,⟨Z3527,(R Z6512 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z916 u86 86),Z4501,Z7323,(R Z916 u86 86)⟩,⟨Z1955,(R (R Z5287 u87 87) u109 109),Z1955,Z1955⟩,⟨(R u117 Z2747 117),(R Z5772 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3721,Z6768,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z6809,(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z4545,Z7380,(R u4 Z986 4)⟩,⟨Z2014,Z5325,Z2014,Z2014⟩,⟨(R u117 Z2784 117),Z5805,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4134 u86 86),Z6937,(R u65 Z208 65)⟩,⟨Z1282,Z4656,Z7597,Z1282⟩,⟨Z2235,Z5427,Z2235,Z2235⟩,⟨(R u57 Z2951 57),Z6050,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4245 u87 87),Z7084,(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5106 u86 86),(R Z7849 u46 46),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,Z5552,Z2459,Z2459⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6282,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4378,Z7199,(R u15 Z716 15)⟩,⟨Z1803,(R Z5206 u87 87),Z1803,Z1803⟩,⟨Z2680,(R Z5711 u106 106),Z2680,Z2680⟩,⟨Z3570,Z6642,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R Z6852 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4572 u106 106),Z7425,(R u53 Z1032 53)⟩,⟨Z2052,Z5356,Z2052,Z2052⟩,⟨Z2859,(R Z5830 u109 109),Z2859,Z2859⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4157 u86 86) u109 109),(R Z6978 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1338,Z4698,(R Z7678 u46 46),Z1338⟩,⟨Z2274,(R Z5466 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3003 57),Z6118,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4283 u109 109),Z7115,(R u4 Z554 4)⟩,⟨(R u63 Z1566 63),(R (R Z5138 u86 86) u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2503 u128 128),Z5570,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3353,Z6340,Z3353,Z3353⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4404,(R Z7259 u104 104),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1836 4),(R Z5230 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2709,(R Z5729 u109 109),Z2709,Z2709⟩,⟨Z3595,Z6717,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,Z6886,(R u4 Z147 4)⟩,⟨(R Z1102 u30 30),Z4605,Z7461,(R Z1102 u30 30)⟩,⟨Z2151,(R Z5378 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z5860,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4178 u86 86),Z7028,(R u4 Z346 4)⟩,⟨Z1386,(R (R (R Z5065 u86 86) u87 87) u109 109),(R Z7727 u46 46),Z1386⟩,⟨Z2388,Z5495,Z2388,Z2388⟩,⟨Z3062,Z6172,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z590 68),Z4313,(R Z7154 u46 46),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5159 u86 86),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2598,(R (R Z5664 u106 106) u109 109),Z2598,Z2598⟩,⟨Z3458,Z6442,Z3458,Z3458⟩⟩,⟨⟨Z869,Z4480,Z7298,Z869⟩,⟨(R u117 Z1907 117),(R Z5265 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z5758 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R Z6744 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3915,Z6914,(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R Z4632 u109 109),(R Z7508 u46 46),(R u96 Z1228 96)⟩,⟨Z2215,Z5401,Z2215,Z2215⟩,⟨(R u121 Z2935 121),Z5994,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4212 u87 87),Z7059,(R u65 Z421 65)⟩,⟨(R u96 Z1421 96),(R Z5084 u86 86),(R Z7799 u46 46),(R u96 Z1421 96)⟩,⟨Z2412,(R Z5532 u106 106),Z2412,Z2412⟩,⟨(R Z3104 u128 128),Z6234,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4346,Z7181,(R u14 Z657 14)⟩,⟨Z1729,(R Z5179 u86 86),Z1729,Z1729⟩,⟨Z2646,(R Z5683 u109 109),Z2646,Z2646⟩,⟨Z3533,Z6526,Z3533,Z3533⟩⟩,⟨⟨Z935,Z4506,(R Z7337 u104 104),Z935⟩,⟨Z1969,(R Z5292 u87 87),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z5777 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,(R Z6775 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,Z6821,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4557 u106 106) u109 109),(R Z7388 u46 46),(R u68 Z999 68)⟩,⟨Z2021,Z5331,Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z5814,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4143 u86 86),Z6941,(R u65 Z218 65)⟩,⟨(R Z1310 u30 30),Z4666,(R (R Z7619 u46 46) u104 104),(R Z1310 u30 30)⟩,⟨Z2239,Z5445,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6070,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z517,Z4257,(R Z7091 u46 46),Z517⟩,⟨(R u94 Z1476 94),(R Z5110 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2463,Z5556,Z2463,Z2463⟩,⟨(R u64 Z3278 64),Z6294,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4384 u106 106),Z7206,(R u15 Z720 15)⟩,⟨Z1814,(R Z5215 u87 87),Z1814,Z1814⟩,⟨Z2693,(R Z5715 u106 106),Z2693,Z2693⟩,⟨Z3577,(R Z6662 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R Z6865 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4578 u106 106),Z7432,(R u53 Z1043 53)⟩,⟨Z2056,Z5361,Z2056,Z2056⟩,⟨(R u64 Z2877 64),Z5838,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z304,(R Z4162 u86 86),(R Z7003 u104 104),Z304⟩,⟨Z1349,Z4704,(R Z7699 u104 104),Z1349⟩,⟨Z2285,(R Z5471 u106 106),Z2285,Z2285⟩,⟨(R u57 Z3013 57),Z6133,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4288,Z7125,(R u4 Z561 4)⟩,⟨(R u15 Z1570 15),(R Z5145 u86 86),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5575,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z6366,Z3373,Z3373⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4408,Z7263,(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),(R Z5247 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z5739,Z2715,Z2715⟩,⟨Z3637,(R Z6725 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3878,(R Z6897 u46 46),(R u4 Z151 4)⟩,⟨Z1146,Z4609,(R Z7468 u104 104),Z1146⟩,⟨Z2160,Z5383,Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z5869,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4184 u86 86),Z7038,(R u4 Z353 4)⟩,⟨Z1391,(R (R Z5070 u86 86) u87 87),(R Z7778 u46 46),Z1391⟩,⟨(R (R Z2398 u78 78) u109 109),Z5503,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3072,Z6182,Z3072,Z3072⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4324,(R Z7161 u104 104),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5165 u86 86) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2607,(R Z5668 u106 106),Z2607,Z2607⟩,⟨Z3486,(R Z6478 u46 46),Z3486,Z3486⟩⟩,⟨⟨Z885,Z4485,Z7302,Z885⟩,⟨Z1925,(R (R Z5271 u87 87) u106 106),Z1925,Z1925⟩,⟨(R u117 Z2738 117),(R (R Z5763 u106 106) u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3708,Z6750,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3962,Z6919,(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R Z4637 u109 109),Z7519,(R u57 Z1242 57)⟩,⟨Z2220,Z5408,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z6010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4222 u87 87) u109 109),Z7065,(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),(R Z5090 u86 86),(R Z7813 u46 46),(R u96 Z1427 96)⟩,⟨(R u15 Z2416 15),Z5538,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),Z6246,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4353,Z7185,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1760 u106 106),(R Z5184 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,Z5689,Z2659,Z2659⟩,⟨Z3539,(R Z6588 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z958,Z4517,Z7344,Z958⟩,⟨(R Z1973 u104 104),(R Z5303 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2755 53),(R Z5784 u106 106),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,Z6782,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z6789 u46 46),(R u1 Z7 1)⟩,⟨Z970,Z4530,(R Z7364 u104 104),Z970⟩,⟨Z1984,Z5313,Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R Z5794 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,(R Z4125 u86 86),(R Z6926 u104 104),Z175⟩,⟨(R u121 Z1268 121),(R Z4642 u109 109),(R Z7557 u46 46),(R u121 Z1268 121)⟩,⟨Z2225,Z5420,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z6030,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4234 u87 87),Z7073,(R u14 Z452 14)⟩,⟨(R u96 Z1438 96),(R Z5096 u86 86),(R (R Z7833 u46 46) u104 104),(R u96 Z1438 96)⟩,⟨Z2432,(R Z5544 u106 106),Z2432,Z2432⟩,⟨(R u64 (R u63 Z3218 63) 64),Z6266,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4361,Z7191,(R u15 Z709 15)⟩,⟨Z1765,(R Z5193 u87 87),Z1765,Z1765⟩,⟨Z2665,Z5699,Z2665,Z2665⟩,⟨Z3547,Z6610,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z6830,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4562 u106 106),Z7398,(R u68 Z1010 68)⟩,⟨(R Z2026 u104 104),Z5336,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2819 53),(R Z5821 u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4148 u86 86),Z6948,(R u14 Z242 14)⟩,⟨(R u94 Z1315 94),Z4679,Z7655,(R u94 Z1315 94)⟩,⟨Z2245,Z5455,Z2245,Z2245⟩,⟨(R u121 Z2977 121),Z6090,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4266,Z7099,(R Z541 u79 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5129 u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u64 Z2474 64),(R Z5562 u109 109),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3331,Z6318,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z725 15),(R Z4392 u109 109),Z7229,(R u15 Z725 15)⟩,⟨(R u4 Z1822 4),(R Z5223 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z5721,Z2700,Z2700⟩,⟨Z3585,Z6682,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R Z6874 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4584 u106 106),Z7453,Z1088⟩,⟨(R u57 Z2093 57),Z5369,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2898,Z5844,Z2898,Z2898⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4169 u86 86),Z7009,(R (R Z333 u79 79) u87 87)⟩,⟨Z1370,Z4722,(R Z7708 u46 46),Z1370⟩,⟨(R Z2292 u106 106),(R Z5483 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3029 121),(R Z6145 u104 104),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4297,(R Z7141 u46 46),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5151 u86 86) u106 106),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5582,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z6402,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4414,(R (R Z7279 u46 46) u104 104),(R u65 Z843 65)⟩,⟨Z1871,(R Z5254 u87 87),Z1871,Z1871⟩,⟨(R u53 Z2722 53),Z5748,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3665,Z6734,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3883,Z6905,(R u68 Z159 68)⟩,⟨Z1182,Z4616,(R Z7477 u104 104),Z1182⟩,⟨Z2196,(R Z5392 u109 109),Z2196,Z2196⟩,⟨(R u57 Z2928 57),Z5966,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4196 u87 87),Z7048,(R u68 Z372 68)⟩,⟨Z1397,(R Z5077 u86 86),(R Z7787 u46 46),Z1397⟩,⟨Z2403,(R Z5524 u109 109),Z2403,Z2403⟩,⟨Z3093,Z6206,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4330 u106 106),Z7170,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5170 u86 86) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z5674,Z2613,Z2613⟩,⟨Z3495,Z6500,Z3495,Z3495⟩⟩,⟨⟨(R Z913 u86 86),Z4496,(R Z7316 u46 46),(R Z913 u86 86)⟩,⟨(R Z1948 u46 46),(R Z5281 u87 87),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),(R Z5769 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3716,Z6764,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z6797,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z4541,Z7368,(R u4 Z980 4)⟩,⟨Z2001,Z5320,Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z5799,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4129 u86 86),Z6932,(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),Z4650,(R Z7574 u46 46),(R u121 Z1277 121)⟩,⟨Z2232,Z5424,Z2232,Z2232⟩,⟨(R u57 Z2948 57),Z6040,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4241 u87 87),Z7079,(R Z487 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5100 u86 86),(R Z7840 u104 104),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5548 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6276,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4374,(R Z7196 u104 104),(R u15 Z713 15)⟩,⟨Z1796,(R Z5203 u87 87),Z1796,Z1796⟩,⟨Z2670,Z5705,Z2670,Z2670⟩,⟨Z3566,(R Z6630 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z6849,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4566 u106 106),Z7414,(R u68 Z1016 68)⟩,⟨Z2033,(R Z5353 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R Z5826 u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z258,(R (R Z4152 u86 86) u106 106),Z6956,Z258⟩,⟨(R u94 Z1326 94),Z4686,(R Z7669 u46 46),(R u94 Z1326 94)⟩,⟨Z2267,Z5462,Z2267,Z2267⟩,⟨Z2999,Z6106,Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4274 u106 106),Z7110,Z546⟩,⟨Z1553,(R Z5133 u86 86),Z1553,Z1553⟩,⟨Z2493,Z5567,Z2493,Z2493⟩,⟨Z3339,(R Z6334 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z731 15),Z4398,(R Z7242 u104 104),(R u15 Z731 15)⟩,⟨(R u4 Z1831 4),(R (R Z5227 u87 87) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,(R Z5726 u109 109),Z2705,Z2705⟩,⟨Z3591,Z6702,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,Z6881,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z4598,(R Z7457 u46 46),Z1099⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5375 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R Z2909 u104 104) u128 128),Z5850,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4174 u86 86),(R (R Z7023 u46 46) u104 104),(R u4 Z340 4)⟩,⟨Z1379,(R (R Z5059 u86 86) u87 87),(R Z7720 u104 104),Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),Z5488,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3050 u127 127),Z6158,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u68 Z586 68),Z4305,(R Z7148 u46 46),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R (R Z5155 u86 86) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2582,Z5659,Z2582,Z2582⟩,⟨Z3452,Z6424,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z854 65),(R Z4473 u106 106),Z7290,(R u65 Z854 65)⟩,⟨Z1893,(R Z5259 u87 87),Z1893,Z1893⟩,⟨(R u53 Z2728 53),(R Z5755 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,Z6740,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3889,Z6910,(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),(R Z4626 u109 109),Z7492,(R Z1207 u32 32)⟩,⟨Z2210,Z5397,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z5981,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4206 u87 87),Z7054,(R u1 Z398 1)⟩,⟨Z1418,(R Z5081 u86 86),(R Z7792 u46 46),Z1418⟩,⟨(R u15 Z2408 15),Z5528,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3101 u128 128),Z6222,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4340 u109 109),Z7177,(R (R Z651 u79 79) u109 109)⟩,⟨Z1723,(R Z5175 u86 86),Z1723,Z1723⟩,⟨Z2636,Z5678,Z2636,Z2636⟩,⟨Z3528,Z6514,Z3528,Z3528⟩⟩,⟨⟨Z917,Z4502,(R Z7328 u46 46),Z917⟩,⟨Z1957,(R (R Z5288 u87 87) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z5774 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,Z6770,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z6810,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z4546,(R (R Z7384 u46 46) u104 104),(R u4 Z987 4)⟩,⟨Z2016,Z5328,Z2016,Z2016⟩,⟨(R u117 Z2785 117),Z5807,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4136 u86 86),Z6938,(R u65 Z212 65)⟩,⟨Z1288,Z4658,(R Z7599 u104 104),Z1288⟩,⟨Z2236,Z5428,Z2236,Z2236⟩,⟨(R u57 Z2952 57),Z6052,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4246 u87 87),Z7086,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1473 u61 61),(R (R Z5107 u86 86) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u64 Z2460 64),Z5553,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6284,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4380,Z7200,(R u15 Z717 15)⟩,⟨Z1805,(R Z5208 u87 87),Z1805,Z1805⟩,⟨Z2681,(R Z5712 u106 106),Z2681,Z2681⟩,⟨Z3572,(R Z6654 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,Z6853,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4573 u106 106),(R Z7428 u104 104),(R u53 Z1036 53)⟩,⟨Z2053,Z5357,Z2053,Z2053⟩,⟨Z2865,(R Z5832 u109 109),Z2865,Z2865⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4158 u86 86) u109 109),Z6983,(R (R Z280 u78 78) u86 86)⟩,⟨Z1341,Z4700,(R Z7682 u46 46),Z1341⟩,⟨Z2275,(R Z5467 u106 106),Z2275,Z2275⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6121,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4284 u109 109),Z7116,(R u4 Z555 4)⟩,⟨(R u15 Z1567 15),(R (R Z5140 u86 86) u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5572,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3355,Z6342,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4405,Z7260,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1837 4),(R Z5231 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2710,(R Z5730 u109 109),Z2710,Z2710⟩,⟨Z3596,Z6718,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3875,Z6887,(R u4 Z148 4)⟩,⟨Z1134,Z4606,(R Z7462 u104 104),Z1134⟩,⟨(R Z2157 u46 46),(R Z5379 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),Z5863,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4180 u86 86),(R Z7031 u46 46),(R u4 Z347 4)⟩,⟨Z1388,(R (R Z5066 u86 86) u87 87),Z7730,Z1388⟩,⟨(R (R Z2395 u106 106) u109 109),Z5497,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u64 Z3069 64),Z6174,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4314,Z7155,(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5160 u86 86),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2599,(R Z5665 u106 106),Z2599,Z2599⟩,⟨Z3462,Z6450,Z3462,Z3462⟩⟩,⟨⟨Z873,(R Z4481 u109 109),Z7299,Z873⟩,⟨(R u117 Z1909 117),(R Z5266 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z5759 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z6745,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3930,Z6915,(R u68 Z167 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z4633 u109 109),Z7509,(R (R Z1231 u86 86) u87 87)⟩,⟨Z2216,Z5404,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z5998,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4214 u87 87) u106 106),(R Z7062 u104 104),(R u65 Z422 65)⟩,⟨Z1424,(R Z5085 u86 86),Z7800,Z1424⟩,⟨(R u63 Z2413 63),(R Z5534 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6236,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4348,(R Z7182 u104 104),(R u14 Z663 14)⟩,⟨Z1734,(R Z5180 u86 86),Z1734,Z1734⟩,⟨Z2647,(R Z5684 u109 109),Z2647,Z2647⟩,⟨Z3534,Z6570,Z3534,Z3534⟩⟩,⟨⟨Z938,Z4508,(R Z7339 u46 46),Z938⟩,⟨Z1970,(R Z5295 u87 87),Z1970,Z1970⟩,⟨(R u117 Z2752 117),(R Z5779 u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3730,Z6776,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R Z6823 u104 104),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z4558 u106 106) u109 109),Z7389,(R u68 Z1002 68)⟩,⟨Z2022,(R Z5332 u109 109),Z2022,Z2022⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z5817 u109 109),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4144 u86 86),(R Z6942 u46 46),(R u65 Z219 65)⟩,⟨(R Z1311 u30 30),Z4668,(R Z7627 u46 46),(R Z1311 u30 30)⟩,⟨Z2240,Z5448,Z2240,Z2240⟩,⟨(R u57 Z2956 57),(R Z6078 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z523,Z4258,Z7092,Z523⟩,⟨(R u94 Z1479 94),(R Z5111 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u64 Z2464 64),Z5557,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6302,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4386,Z7212,(R u15 Z721 15)⟩,⟨Z1815,(R Z5216 u87 87),Z1815,Z1815⟩,⟨Z2694,(R Z5717 u109 109),Z2694,Z2694⟩,⟨Z3578,(R Z6664 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,Z6866,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4579 u106 106),Z7435,(R u117 Z1067 117)⟩,⟨Z2083,(R Z5363 u106 106),Z2083,Z2083⟩,⟨Z2878,Z5839,Z2878,Z2878⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4165 u86 86),Z7004,(R (R Z328 u79 79) u87 87)⟩,⟨Z1358,Z4713,Z7700,Z1358⟩,⟨Z2287,Z5476,Z2287,Z2287⟩,⟨(R u57 Z3014 57),Z6134,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4289,Z7137,(R u4 Z563 4)⟩,⟨(R u63 Z1571 63),(R Z5146 u86 86),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5577,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z6370,Z3375,Z3375⟩⟩,⟨⟨Z811,Z4409,Z7265,Z811⟩,⟨(R u68 Z1854 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,Z5741,Z2716,Z2716⟩,⟨Z3642,(R Z6727 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,Z6898,(R u4 Z154 4)⟩,⟨Z1151,Z4610,(R Z7470 u46 46),Z1151⟩,⟨(R Z2161 u46 46),Z5386,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),Z5954,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4190 u87 87),Z7039,(R u68 Z361 68)⟩,⟨Z1392,(R (R Z5071 u86 86) u87 87),Z7779,Z1392⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5504,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3076,Z6184,Z3076,Z3076⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4325,(R Z7163 u46 46),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u1 Z1663 1),(R (R Z5166 u86 86) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z5669 u106 106),Z2608,Z2608⟩,⟨Z3488,(R Z6480 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z887,Z4488,(R Z7303 u46 46),Z887⟩,⟨Z1931,(R (R Z5273 u87 87) u106 106),Z1931,Z1931⟩,⟨(R u117 Z2739 117),(R (R Z5764 u106 106) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3710,Z6751,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3966,Z6920,(R u68 Z171 68)⟩,⟨(R u57 Z1244 57),(R Z4638 u109 109),Z7534,(R u57 Z1244 57)⟩,⟨Z2221,Z5410,Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R Z6014 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4224 u87 87) u109 109),Z7068,(R u65 Z430 65)⟩,⟨Z1429,(R (R Z5092 u86 86) u106 106),(R (R Z7819 u46 46) u104 104),Z1429⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5539,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3203 94),Z6252,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4354,Z7186,(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1761,(R Z5185 u86 86),Z1761,Z1761⟩,⟨Z2660,Z5691,Z2660,Z2660⟩,⟨Z3540,Z6590,Z3540,Z3540⟩⟩,⟨⟨(R Z964 u87 87),Z4520,(R Z7349 u46 46),(R Z964 u87 87)⟩,⟨(R Z1974 u104 104),(R Z5305 u87 87),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2756 53),(R Z5786 u106 106),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,Z6784,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z6790,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4537,Z7365,(R u4 Z973 4)⟩,⟨Z1986,Z5315,Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z5796,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4126 u86 86),Z6927,(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z4643 u109 109),(R Z7561 u46 46),(R u121 Z1270 121)⟩,⟨Z2226,(R Z5421 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2945 121),Z6034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4236 u87 87),(R Z7076 u104 104),(R u14 Z453 14)⟩,⟨(R u96 Z1439 96),(R Z5097 u86 86),(R Z7834 u104 104),(R u96 Z1439 96)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5545 u106 106),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z6269 u104 104),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4362,Z7193,(R u15 Z710 15)⟩,⟨Z1782,(R Z5194 u87 87),Z1782,Z1782⟩,⟨Z2666,Z5700,Z2666,Z2666⟩,⟨Z3548,(R Z6614 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z6835 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4563 u106 106),Z7402,(R u68 Z1012 68)⟩,⟨(R Z2027 u104 104),Z5337,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z5823 u109 109),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z4149 u86 86) u106 106),Z6950,(R u14 Z243 14)⟩,⟨(R u94 Z1319 94),Z4681,(R Z7656 u46 46),(R u94 Z1319 94)⟩,⟨Z2248,(R Z5456 u109 109),Z2248,Z2248⟩,⟨(R u121 Z2979 121),Z6092,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z543,Z4268,(R Z7103 u46 46),Z543⟩,⟨(R u94 Z1533 94),(R (R Z5130 u86 86) u109 109),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2481,(R Z5563 u109 109),Z2481,Z2481⟩,⟨Z3333,Z6322,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z727 15),Z4393,(R Z7234 u46 46),(R u15 Z727 15)⟩,⟨(R u4 Z1825 4),(R Z5224 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z5722,Z2701,Z2701⟩,⟨Z3586,(R Z6690 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,Z6875,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1095,(R Z4589 u109 109),Z7454,Z1095⟩,⟨(R u57 Z2095 57),Z5371,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2906 u104 104) u128 128),Z5845,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z334,(R Z4170 u86 86),(R Z7010 u104 104),Z334⟩,⟨Z1375,Z4724,Z7709,Z1375⟩,⟨(R Z2294 u106 106),(R Z5484 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3039 121),(R Z6146 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4298,Z7142,(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5152 u86 86) u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2560,Z5584,Z2560,Z2560⟩,⟨Z3427,Z6416,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4416,(R Z7280 u104 104),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z5255 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z5750,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,Z6736,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,Z6906,(R u68 Z160 68)⟩,⟨Z1185,(R Z4621 u109 109),(R Z7479 u46 46),Z1185⟩,⟨Z2198,(R Z5393 u109 109),Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),Z5970,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4197 u87 87),(R Z7049 u46 46),(R u68 Z377 68)⟩,⟨Z1398,(R (R Z5078 u86 86) u106 106),Z7788,Z1398⟩,⟨(R u63 Z2404 63),Z5525,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3098,(R Z6210 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4333,Z7173,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5172 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z5675,Z2623,Z2623⟩,⟨Z3498,Z6502,Z3498,Z3498⟩⟩,⟨⟨Z914,Z4498,Z7317,Z914⟩,⟨(R Z1949 u46 46),(R Z5283 u87 87),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),(R Z5770 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3718,Z6766,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R Z6802 u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z4542,(R Z7373 u46 46),(R u4 Z982 4)⟩,⟨Z2002,Z5321,Z2002,Z2002⟩,⟨(R u117 Z2781 117),Z5800,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4130 u86 86),Z6934,(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z4652,Z7579,(R u121 Z1279 121)⟩,⟨Z2233,Z5425,Z2233,Z2233⟩,⟨(R u57 Z2949 57),Z6042,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4242 u87 87),Z7082,(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5103 u86 86),(R Z7843 u46 46),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5549 u106 106),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z6278 u46 46),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4376,Z7197,(R u15 Z714 15)⟩,⟨Z1797,(R Z5204 u87 87),Z1797,Z1797⟩,⟨Z2671,(R (R Z5709 u106 106) u109 109),Z2671,Z2671⟩,⟨Z3568,Z6634,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z6850 u104 104),(R u65 Z34 65)⟩,⟨Z1023,(R Z4569 u106 106),(R Z7419 u46 46),Z1023⟩,⟨Z2044,Z5354,Z2044,Z2044⟩,⟨(R u117 Z2835 117),(R Z5828 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4153 u86 86),(R Z6967 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨Z1328,Z4688,(R (R Z7674 u46 46) u104 104),Z1328⟩,⟨Z2268,(R Z5464 u106 106),Z2268,Z2268⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6110,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4281 u109 109),(R Z7112 u104 104),(R u4 Z548 4)⟩,⟨Z1564,(R Z5134 u86 86),Z1564,Z1564⟩,⟨(R (R Z2501 u104 104) u128 128),Z5568,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3341,(R Z6336 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z758,Z4400,(R Z7244 u46 46),Z758⟩,⟨(R u4 Z1833 4),(R Z5228 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2706,(R Z5727 u109 109),Z2706,Z2706⟩,⟨Z3593,Z6715,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,Z6884,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),Z4600,Z7458,(R Z1100 u30 30)⟩,⟨Z2138,(R Z5376 u106 106),Z2138,Z2138⟩,⟨(R (R Z2910 u104 104) u128 128),Z5855,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4175 u86 86),(R Z7024 u104 104),(R u4 Z341 4)⟩,⟨Z1381,(R (R Z5061 u86 86) u87 87),(R Z7723 u46 46),Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z5490,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3052,Z6162,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z587 68),Z4306,Z7149,(R u68 Z587 68)⟩,⟨(R u96 Z1638 96),(R (R Z5157 u86 86) u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2583,Z5661,Z2583,Z2583⟩,⟨Z3454,(R Z6428 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4474 u106 106),Z7295,Z859⟩,⟨(R u117 Z1900 117),(R (R Z5260 u87 87) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R Z5756 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3682,(R Z6742 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3890,(R Z6911 u104 104),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),(R Z4628 u109 109),Z7493,(R Z1208 u32 32)⟩,⟨Z2212,Z5399,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z5982,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4208 u87 87),Z7056,(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R Z5082 u86 86),Z7794,(R Z1419 u32 32)⟩,⟨(R u63 Z2409 63),Z5529,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3102,Z6224,Z3102,Z3102⟩⟩,⟨⟨(R u14 Z653 14),Z4344,Z7179,(R u14 Z653 14)⟩,⟨Z1724,(R Z5176 u86 86),Z1724,Z1724⟩,⟨Z2639,(R Z5680 u109 109),Z2639,Z2639⟩,⟨Z3530,(R Z6518 u46 46),Z3530,Z3530⟩⟩,⟨⟨Z924,Z4504,Z7329,Z924⟩,⟨Z1959,(R (R Z5289 u87 87) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R Z5775 u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,(R Z6773 u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z6814 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),Z4548,(R Z7385 u104 104),(R u4 Z989 4)⟩,⟨Z2018,Z5329,Z2018,Z2018⟩,⟨(R u117 Z2787 117),Z5811,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4141 u86 86),Z6939,(R u65 Z213 65)⟩,⟨Z1291,Z4660,(R Z7601 u46 46),Z1291⟩,⟨Z2237,Z5429,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6054,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4248 u87 87),Z7087,Z493⟩,⟨(R u94 Z1474 94),(R Z5108 u86 86),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2461,Z5554,Z2461,Z2461⟩,⟨(R u64 Z3275 64),Z6286,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4381 u106 106),Z7202,(R u15 Z718 15)⟩,⟨Z1808,(R (R Z5212 u87 87) u106 106),Z1808,Z1808⟩,⟨Z2691,(R Z5713 u106 106),Z2691,Z2691⟩,⟨Z3574,(R (R Z6658 u46 46) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,Z6854,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4574 u106 106),(R Z7430 u46 46),(R u53 Z1038 53)⟩,⟨Z2054,Z5358,Z2054,Z2054⟩,⟨Z2869,(R Z5833 u109 109),Z2869,Z2869⟩⟩,⟨⟨Z281,(R (R Z4160 u86 86) u109 109),(R Z6988 u46 46),Z281⟩,⟨Z1346,Z4701,(R Z7683 u46 46),Z1346⟩,⟨Z2276,(R Z5468 u106 106),Z2276,Z2276⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6122,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z557 4),Z4285,Z7119,(R u4 Z557 4)⟩,⟨(R u63 Z1568 63),(R Z5141 u86 86),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5573,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3357,Z6350,Z3357,Z3357⟩⟩,⟨⟨(R u96 Z803 96),Z4406,(R Z7261 u46 46),(R u96 Z803 96)⟩,⟨(R u4 Z1838 4),(R Z5232 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,Z5732,Z2713,Z2713⟩,⟨Z3613,Z6719,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3876,Z6888,(R u4 Z149 4)⟩,⟨Z1135,Z4607,(R Z7464 u46 46),Z1135⟩,⟨(R Z2158 u46 46),(R Z5380 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),Z5864,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4181 u86 86),Z7034,(R u4 Z351 4)⟩,⟨Z1389,(R (R Z5067 u86 86) u87 87),(R Z7772 u46 46),Z1389⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5499,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u64 Z3070 64),Z6176,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z595,Z4316,(R (R Z7159 u46 46) u104 104),Z595⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5161 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2600,(R Z5666 u106 106),Z2600,Z2600⟩,⟨Z3465,Z6462,Z3465,Z3465⟩⟩,⟨⟨Z879,(R Z4482 u109 109),Z7300,Z879⟩,⟨(R u117 Z1913 117),(R (R (R Z5269 u87 87) u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z5761 u106 106) u109 109),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3696,Z6748,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3934 u106 106),Z6917,(R u68 Z168 68)⟩,⟨Z1235,(R Z4634 u109 109),Z7513,Z1235⟩,⟨Z2217,Z5405,Z2217,Z2217⟩,⟨(R u121 Z2937 121),Z6002,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4217 u87 87),Z7063,(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),(R Z5086 u86 86),(R Z7805 u104 104),(R u96 Z1425 96)⟩,⟨(R u15 Z2414 15),Z5536,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6238,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4350,Z7183,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1744,(R Z5181 u86 86),Z1744,Z1744⟩,⟨Z2649,(R Z5685 u109 109),Z2649,Z2649⟩,⟨Z3536,(R Z6578 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z941,(R Z4513 u106 106),Z7340,Z941⟩,⟨(R Z1971 u104 104),(R Z5296 u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2753,(R Z5781 u106 106),Z2753,Z2753⟩,⟨Z3732,Z6779,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z6825 u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z4559 u106 106) u109 109),(R Z7392 u46 46),(R u68 Z1004 68)⟩,⟨Z2023,Z5333,Z2023,Z2023⟩,⟨(R u53 Z2810 53),(R Z5818 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R Z4145 u86 86),Z6943,Z225⟩,⟨Z1312,Z4674,Z7634,Z1312⟩,⟨Z2241,Z5449,Z2241,Z2241⟩,⟨(R u121 Z2973 121),Z6082,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z529,Z4259,Z7093,Z529⟩,⟨(R u94 Z1481 94),(R Z5112 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u64 Z2471 64),(R Z5559 u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3317,Z6306,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z722 15),Z4388,(R Z7221 u104 104),(R u15 Z722 15)⟩,⟨Z1816,(R Z5218 u87 87),Z1816,Z1816⟩,⟨Z2697,Z5718,Z2697,Z2697⟩,⟨Z3581,(R Z6666 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R (R Z6870 u46 46) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4580 u106 106),(R Z7440 u46 46),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R Z5365 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2879 64),Z5840,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4166 u86 86),(R Z7005 u46 46),(R Z329 u79 79)⟩,⟨Z1363,Z4714,(R Z7701 u46 46),Z1363⟩,⟨(R Z2289 u106 106),Z5477,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3015 57),Z6138,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4290,Z7138,(R u4 Z564 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5148 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5578,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z6386 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4410,Z7269,(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z5249 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,Z5743,Z2717,Z2717⟩,⟨Z3645,Z6728,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,Z6901,(R u4 Z156 4)⟩,⟨Z1153,Z4612,Z7471,Z1153⟩,⟨(R Z2162 u46 46),Z5388,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),Z5957,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4192 u87 87),Z7040,(R u68 Z365 68)⟩,⟨Z1393,(R Z5073 u86 86),(R Z7782 u104 104),Z1393⟩,⟨(R (R Z2400 u78 78) u106 106),Z5506,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3086,Z6192,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z609 14),Z4326,Z7164,(R u14 Z609 14)⟩,⟨(R u65 Z1689 65),(R (R Z5167 u86 86) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z5670 u106 106),Z2609,Z2609⟩,⟨Z3489,Z6486,Z3489,Z3489⟩⟩,⟨⟨Z888,Z4490,Z7304,Z888⟩,⟨Z1937,(R (R Z5274 u87 87) u106 106),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z5765 u106 106) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3712,Z6755,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4121 u86 86) u87 87),Z6923,(R u68 Z172 68)⟩,⟨(R u57 Z1245 57),(R Z4639 u109 109),(R Z7535 u46 46),(R u57 Z1245 57)⟩,⟨Z2222,Z5413,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z6016 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4226 u87 87),Z7069,(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R Z5093 u86 86),(R Z7823 u46 46),(R u96 Z1433 96)⟩,⟨(R u63 Z2418 63),Z5540,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R u94 Z3204 94),Z6258,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u15 Z706 15),Z4356,Z7188,(R u15 Z706 15)⟩,⟨(R Z1762 u106 106),(R Z5187 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z5693,Z2661,Z2661⟩,⟨Z3542,Z6592,Z3542,Z3542⟩⟩,⟨⟨(R Z966 u87 87),(R Z4522 u109 109),Z7350,(R Z966 u87 87)⟩,⟨(R Z1976 u104 104),(R Z5307 u87 87),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2757 53),(R Z5789 u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3738,Z6785,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z6793,(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4538,(R Z7366 u46 46),(R u4 Z976 4)⟩,⟨Z1990,(R Z5317 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z5797,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4127 u86 86),(R Z6928 u46 46),(R u1 Z180 1)⟩,⟨(R u121 Z1274 121),(R Z4644 u109 109),Z7564,(R u121 Z1274 121)⟩,⟨Z2228,Z5422,Z2228,Z2228⟩,⟨Z2946,Z6036,Z2946,Z2946⟩⟩,⟨⟨Z456,(R Z4238 u87 87),Z7077,Z456⟩,⟨Z1444,(R Z5098 u86 86),(R (R Z7837 u46 46) u104 104),Z1444⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5546 u106 106),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6270 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u15 Z711 15),Z4364,Z7194,(R u15 Z711 15)⟩,⟨Z1787,(R (R Z5198 u87 87) u106 106),Z1787,Z1787⟩,⟨Z2667,Z5702,Z2667,Z2667⟩,⟨Z3550,Z6618,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z6836,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4564 u106 106),(R Z7407 u46 46),(R u68 Z1013 68)⟩,⟨(R Z2028 u104 104),Z5338,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z5824 u109 109),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4150 u86 86) u106 106),Z6951,(R u14 Z248 14)⟩,⟨(R u94 Z1320 94),Z4682,Z7657,(R u94 Z1320 94)⟩,⟨Z2254,Z5457,Z2254,Z2254⟩,⟨(R u121 Z2981 121),Z6094,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4270,Z7104,(R Z544 u79 79)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5131 u86 86),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2484,(R Z5564 u109 109),Z2484,Z2484⟩,⟨Z3335,(R Z6326 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4396,Z7235,(R u15 Z728 15)⟩,⟨(R u4 Z1827 4),(R (R Z5225 u87 87) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,Z5723,Z2703,Z2703⟩,⟨Z3587,(R Z6692 u46 46),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R Z6878 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1097 u30 30),(R Z4592 u109 109),(R Z7455 u104 104),(R Z1097 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5373 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),Z5847,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4171 u86 86),Z7013,(R u4 Z335 4)⟩,⟨Z1377,(R (R Z5057 u86 86) u87 87),(R Z7714 u46 46),Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5485 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z3040 121),Z6150,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4301,Z7143,(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5153 u86 86) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2576,Z5654,Z2576,Z2576⟩,⟨Z3428,Z6418,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),Z4469,(R Z7283 u46 46),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R Z5256 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),(R (R Z5753 u106 106) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,Z6737,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,Z6908,(R u68 Z161 68)⟩,⟨Z1186,(R Z4624 u109 109),(R Z7483 u46 46),Z1186⟩,⟨Z2202,(R Z5394 u109 109),Z2202,Z2202⟩,⟨(R u121 Z2930 121),Z5974,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4198 u87 87),Z7050,(R Z384 u104 104)⟩,⟨Z1410,(R Z5079 u86 86),Z7789,Z1410⟩,⟨(R u15 Z2405 15),Z5526,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3099 u128 128),Z6214,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4336,Z7175,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R Z5173 u86 86),Z1712,Z1712⟩,⟨Z2634,Z5676,Z2634,Z2634⟩,⟨Z3503,Z6508,Z3503,Z3503⟩⟩,⟨⟨(R Z915 u86 86),Z4499,Z7320,(R Z915 u86 86)⟩,⟨(R Z1950 u46 46),(R (R Z5285 u87 87) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R Z5771 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3719,Z6767,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z6803,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4544,(R Z7379 u46 46),(R u4 Z984 4)⟩,⟨Z2003,Z5323,Z2003,Z2003⟩,⟨(R u117 Z2782 117),Z5803,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4133 u86 86),Z6935,(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z4654,(R Z7582 u104 104),(R u121 Z1280 121)⟩,⟨Z2234,Z5426,Z2234,Z2234⟩,⟨(R u57 Z2950 57),Z6044,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4244 u87 87),Z7083,(R Z490 u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5105 u86 86) u106 106),Z7846,(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,(R Z5551 u109 109),Z2454,Z2454⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z6280 u46 46),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4377,(R Z7198 u46 46),(R u15 Z715 15)⟩,⟨Z1802,(R Z5205 u87 87),Z1802,Z1802⟩,⟨Z2677,(R Z5710 u106 106),Z2677,Z2677⟩,⟨Z3569,(R Z6638 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z6851,Z35⟩,⟨(R u53 Z1027 53),(R Z4570 u106 106),Z7420,(R u53 Z1027 53)⟩,⟨Z2051,(R Z5355 u109 109),Z2051,Z2051⟩,⟨(R u117 Z2844 117),(R Z5829 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4156 u86 86),Z6973,(R Z277 u86 86)⟩,⟨(R u94 Z1331 94),Z4694,(R Z7675 u104 104),(R u94 Z1331 94)⟩,⟨Z2273,(R (R Z5465 u106 106) u109 109),Z2273,Z2273⟩,⟨(R u57 Z3001 57),Z6114,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4282 u109 109),(R Z7114 u46 46),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),(R Z5135 u86 86),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2502 u104 104),Z5569,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3351,Z6338,Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4402,Z7245,(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1834 4),(R Z5229 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2707,(R Z5728 u109 109),Z2707,Z2707⟩,⟨Z3594,Z6716,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,Z6885,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),Z4602,Z7459,(R Z1101 u30 30)⟩,⟨Z2145,(R Z5377 u106 106),Z2145,Z2145⟩,⟨(R (R Z2911 u104 104) u128 128),Z5858,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4177 u86 86),(R Z7027 u46 46),(R u4 Z345 4)⟩,⟨Z1385,(R (R (R Z5063 u86 86) u87 87) u106 106),Z7724,Z1385⟩,⟨(R Z2321 u61 61),Z5492,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u64 Z3059 64),Z6170,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4308,Z7150,(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),(R Z5158 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,(R Z5663 u106 106),Z2585,Z2585⟩,⟨Z3456,(R Z6434 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4476 u106 106),Z7296,Z864⟩,⟨(R u117 Z1903 117),(R Z5264 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),(R Z5757 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,Z6743,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3892,(R Z6913 u46 46),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),(R Z4629 u109 109),Z7494,(R u96 Z1226 96)⟩,⟨Z2214,Z5400,Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z5986,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4209 u87 87),Z7057,(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),(R Z5083 u86 86),(R Z7797 u104 104),(R Z1420 u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5530,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3103 u128 128),Z6226,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4345,Z7180,(R u14 Z654 14)⟩,⟨Z1726,(R Z5178 u86 86),Z1726,Z1726⟩,⟨Z2645,(R Z5681 u109 109),Z2645,Z2645⟩,⟨Z3531,Z6522,Z3531,Z3531⟩⟩,⟨⟨Z930,Z4505,Z7334,Z930⟩,⟨Z1968,(R (R Z5290 u87 87) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R Z5776 u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3727,Z6774,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z6820,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4553 u106 106),(R Z7386 u104 104),(R u4 Z990 4)⟩,⟨Z2020,(R Z5330 u106 106),Z2020,Z2020⟩,⟨Z2806,Z5812,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4142 u86 86),(R Z6940 u104 104),(R u65 Z214 65)⟩,⟨Z1302,Z4665,Z7602,Z1302⟩,⟨Z2238,(R Z5444 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2954 57),Z6060,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4254,Z7088,(R u15 Z512 15)⟩,⟨(R u94 Z1475 94),(R Z5109 u86 86),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u64 Z2462 64),Z5555,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3276 64),Z6288,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4382 u106 106),Z7203,(R u15 Z719 15)⟩,⟨Z1813,(R (R Z5214 u87 87) u109 109),Z1813,Z1813⟩,⟨Z2692,(R Z5714 u106 106),Z2692,Z2692⟩,⟨Z3575,(R (R Z6660 u46 46) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3832,(R Z6859 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4577 u106 106),Z7431,(R u53 Z1041 53)⟩,⟨Z2055,Z5359,Z2055,Z2055⟩,⟨(R u64 Z2876 64),(R Z5835 u109 109),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4161 u86 86),Z6989,(R u15 Z301 15)⟩,⟨Z1347,Z4702,Z7685,Z1347⟩,⟨Z2278,(R Z5469 u106 106),Z2278,Z2278⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6126,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z560 4),Z4286,(R Z7124 u46 46),(R u4 Z560 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5142 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5574,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3359,Z6358,Z3359,Z3359⟩⟩,⟨⟨(R u96 Z804 96),Z4407,Z7262,(R u96 Z804 96)⟩,⟨(R u68 Z1848 68),(R Z5233 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,Z5735,Z2714,Z2714⟩,⟨Z3620,Z6722,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,Z6892,(R u4 Z150 4)⟩,⟨Z1137,Z4608,Z7465,Z1137⟩,⟨(R Z2159 u46 46),(R Z5382 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),Z5866,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4182 u86 86),Z7037,(R u4 Z352 4)⟩,⟨Z1390,(R (R Z5068 u86 86) u87 87),Z7773,Z1390⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5501,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u64 Z3071 64),Z6178,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,Z4322,(R Z7160 u104 104),Z599⟩,⟨(R u96 Z1649 96),(R Z5162 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,(R Z5667 u106 106),Z2602,Z2602⟩,⟨Z3467,(R Z6470 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z882,(R Z4484 u109 109),(R Z7301 u104 104),Z882⟩,⟨Z1924,(R (R Z5270 u87 87) u106 106),Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R (R Z5762 u106 106) u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3707,Z6749,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3959,Z6918,(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R Z4636 u109 109),(R Z7518 u46 46),(R u57 Z1239 57)⟩,⟨Z2219,Z5406,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z6006 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4218 u87 87),(R Z7064 u46 46),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),(R Z5088 u86 86),(R Z7812 u46 46),(R u96 Z1426 96)⟩,⟨(R u63 Z2415 63),Z5537,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3158,Z6242,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4352,(R Z7184 u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1750,(R Z5183 u86 86),Z1750,Z1750⟩,⟨Z2658,Z5687,Z2658,Z2658⟩,⟨Z3538,Z6582,Z3538,Z3538⟩⟩,⟨⟨Z952,(R Z4514 u106 106),Z7341,Z952⟩,⟨(R Z1972 u104 104),(R Z5301 u87 87),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2754 53),(R Z5783 u106 106),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,Z6781,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,Z6826,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R Z4560 u106 106) u109 109),(R Z7393 u46 46),(R u68 Z1006 68)⟩,⟨(R Z2024 u104 104),Z5334,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z5819 u109 109),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z228,(R Z4146 u86 86),Z6944,Z228⟩,⟨(R Z1313 u30 30),Z4676,(R Z7639 u46 46),(R Z1313 u30 30)⟩,⟨Z2242,Z5450,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z6086 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z535,Z4260,Z7096,Z535⟩,⟨Z1499,(R Z5113 u86 86),Z1499,Z1499⟩,⟨Z2472,(R Z5560 u109 109),Z2472,Z2472⟩,⟨Z3321,Z6314,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z723 15),(R Z4389 u109 109),(R Z7223 u46 46),(R u15 Z723 15)⟩,⟨Z1817,(R Z5219 u87 87),Z1817,Z1817⟩,⟨Z2698,Z5719,Z2698,Z2698⟩,⟨Z3582,(R Z6674 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R Z6871 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4581 u106 106),Z7441,(R (R Z1070 u86 86) u87 87)⟩,⟨(R u57 Z2089 57),Z5366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z5841,Z2882,Z2882⟩⟩,⟨⟨(R Z330 u87 87),(R Z4167 u86 86),Z7006,(R Z330 u87 87)⟩,⟨Z1364,Z4716,Z7702,Z1364⟩,⟨(R Z2290 u106 106),Z5479,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),Z6140,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4293,(R Z7139 u104 104),(R u4 Z566 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5579,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z6390,Z3382,Z3382⟩⟩,⟨⟨Z833,Z4412,(R Z7274 u46 46),Z833⟩,⟨(R u68 Z1860 68),(R (R Z5250 u87 87) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z5745,Z2718,Z2718⟩,⟨Z3647,Z6732,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,Z6902,(R u4 Z157 4)⟩,⟨Z1154,Z4613,(R (R Z7475 u46 46) u104 104),Z1154⟩,⟨Z2189,(R Z5390 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z5958,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4193 u87 87),Z7042,(R u68 Z366 68)⟩,⟨Z1394,(R Z5074 u86 86),(R (R Z7783 u46 46) u104 104),Z1394⟩,⟨Z2401,(R Z5522 u106 106),Z2401,Z2401⟩,⟨Z3088,Z6200,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z615 15),Z4328,(R Z7167 u46 46),(R u15 Z615 15)⟩,⟨(R u65 Z1692 65),(R (R Z5168 u86 86) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z5672 u109 109),Z2610,Z2610⟩,⟨Z3491,Z6497,Z3491,Z3491⟩⟩,⟨⟨Z899,Z4491,Z7305,Z899⟩,⟨(R Z1945 u46 46),(R (R Z5275 u87 87) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),(R (R Z5766 u106 106) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3713,(R Z6760 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4122 u86 86) u87 87),Z6924,(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z4640 u109 109),Z7536,(R u57 Z1248 57)⟩,⟨Z2223,Z5415,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6018,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,(R Z4230 u87 87),Z7070,Z436⟩,⟨Z1435,(R (R Z5094 u86 86) u109 109),Z7824,Z1435⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5542 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3205 u128 128),Z6260,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4358,Z7189,(R u15 Z707 15)⟩,⟨(R Z1763 u106 106),(R Z5188 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z5694,Z2662,Z2662⟩,⟨Z3543,Z6594,Z3543,Z3543⟩⟩,⟨⟨Z967,(R Z4524 u109 109),Z7362,Z967⟩,⟨Z1977,(R Z5308 u87 87),Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R Z5792 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3739,(R Z6787 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38355 ok38355)
