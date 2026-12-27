import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293461) (lf 7674728341350577111096) (lf 90117)) (node (lf 99517413499043) (lf 927843786880041018) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1026933972792016974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 828740400520003598) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1253521) (lf 3457357) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 1035953267681312868) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 124807321600014) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056363) (lf 1153043559927758862) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 3691405347) (lf 918828887084285996) (lf 3691405347) (lf 3691405347)) (node (lf 1794259) (lf 1044959919126413348) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 1153030366324899862) (lf 974899) (lf 974899))) (node (node (lf 14698373267) (lf 95666437537838) (lf 14698373267) (lf 14698373267)) (node (lf 1548349) (lf 117659824472116) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185298) (lf 1022438074846249028) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727329235005) (lf 855787294299750436) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335429) (lf 3178789) (lf 8191327247407931654200) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 13691314252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 138553095848026) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 855771899660337166) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3211609) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 139647037456504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 124807186710548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 140749299908628) (lf 15906676909) (lf 15906676909))) (node (node (lf 1466515) (lf 3539327) (lf 1466515) (lf 1466515)) (node (lf 103916265447603) (lf 8486466138791496826924) (lf 103916265447603) (lf 103916265447603)) (node (lf 134155184308434) (lf 846773493613166640) (lf 134155184308434) (lf 134155184308434)) (node (lf 1859795) (lf 855780696961450016) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165839) (lf 1135002772669693998) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 14362001462) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 140754334482524) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141422) (lf 8191183122324250886182) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 303109) (lf 3244337) (lf 1153040264479834172) (lf 303109)) (node (lf 7046766629) (lf 14362001415) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1135033558257041510) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 7674638246268285353998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 102265185058846) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609573945487) (lf 1022424877619511318) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 7969714098252183502870) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 10604290078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512780695877238806) (lf 98967723868206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110882003) (lf 1022424879901212728) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 1153024869437767712) (lf 2007221) (lf 2007221))) (node (node (lf 14966579351) (lf 1026919677798285319) (lf 14966579351) (lf 14966579351)) (node (lf 4094042145) (lf 113262180548666) (lf 4094042145) (lf 4094042145)) (node (lf 69825364418639) (lf 6789077436038792790028) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067261) (lf 1153022671488221232) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598023) (lf 3350935) (lf 1153043563551637572) (lf 598023)) (node (lf 3959791659) (lf 1144034161180262490) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 936853185627815950) (lf 909411) (lf 909411))) (node (node (lf 7600842271574581174406) (lf 3441003) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719405) (lf 125354929586206) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010252525640) (lf 1022425977802244128) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248886993) (lf 7305739397988488773654) (lf 17248886993) (lf 17248886993))) (node (node (lf 14563877015) (lf 927836090298646572) (lf 14563877015) (lf 14563877015)) (node (lf 12416516248) (lf 138550143057966) (lf 12416516248) (lf 12416516248)) (node (lf 8191327264458147414166) (lf 1022431477239513148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1153042461624074272) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2617548835) (lf 117656804573238) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 13691191372) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144036915530023070) (lf 855785093665849356) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326217) (lf 1153040263674527792) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3227927) (lf 8560172056890246201400) (lf 155655)) (node (lf 125905692598437) (lf 12483338298) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 6493929531958414721038) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3178833) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1135032459483644004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1022438071222370318) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 104463671148564) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 7896044227642150830124) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 828753599156125734) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8191345243114743496726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1810593) (lf 927837189676056622) (lf 1810593) (lf 1810593)) (node (lf 33539064504365) (lf 126455917625396) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087323) (lf 1022431477910601798) (lf 14967087323) (lf 14967087323)) (node (lf 14020088513050138345532) (lf 1153035864822644772) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335431) (lf 3162407) (lf 1153042463234687032) (lf 1335431)) (node (lf 783718705347707014) (lf 112159246712908) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 126459138850916) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 8191075022739054264334) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 124808529051668) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 999900278654697492) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 125353386082309) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 8486484153190006341676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1022425978875985968) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 6936804522011184791584) (lf 2007157) (lf 2007157))) (node (node (lf 1288081172555022350) (lf 98965106638900) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1135011022429913260) (lf 15435874358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353243) (lf 140753059471464) (lf 16980353243) (lf 16980353243)) (node (lf 141304358953199) (lf 8117414160427787976742) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1613957) (lf 3473717) (lf 1153049060572987452) (lf 1613957)) (node (lf 11342766245) (lf 117656804851798) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 138001326563388) (lf 15638143177) (lf 15638143177)) (node (lf 13282196222757367775272) (lf 855785093800067086) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81604190059559036492267526) (lf 3359079) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904807) (lf 8043708244528061857822) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 1022439171270885398) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 855774099220496406) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 86870345056286) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 9297996778346138517550) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 999900278990553144) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 972881983854805024) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014031999119) (lf 98964099989511) (lf 105014031999119) (lf 105014031999119)) (node (lf 175925887369248) (lf 9298140900131284402234) (lf 175925887369248) (lf 175925887369248)) (node (lf 12913288357382309134366) (lf 855771899526119436) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227907) (lf 8117414165925346115632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3522881) (lf 1153042464174211142) (lf 335897)) (node (lf 12550774955) (lf 15435874309) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 1044959917515800588) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 140750240202766) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 3288702993) (lf 139648580960286) (lf 3288702993) (lf 3288702993)) (node (lf 1513254010252492816) (lf 1022439171941974048) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153052362330144976) (lf 8191183113528157863958) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 972878685320454294) (lf 11543814188) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1414197357230645298) (lf 9372080992216517935150) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 9076798001593970114710) (lf 1044938474623098940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 6789149506826970382372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476983971) (lf 125353251864630) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 8043744299713359953998) (lf 13490495683) (lf 13490495683)) (node (lf 811075) (lf 8117396131735627300876) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 1153049059767681072) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3408159) (lf 8117459206319666413624) (lf 286731)) (node (lf 8412526037914533249156) (lf 102263507845178) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 14362280022) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 7969669057857863204878) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1006739467) (lf 3342673) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 126452897874022) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 140754333843470) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 828750296124751892) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 837764096744439852) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 1022424878693253158) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 1153049058022850582) (lf 2007219) (lf 2007219))) (node (node (lf 12684894349) (lf 11678048302) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 9371972909123995729972) (lf 8389107765) (lf 8389107765)) (node (lf 14698569931) (lf 140750776721478) (lf 14698569931) (lf 14698569931)) (node (lf 141304224522429) (lf 6936768496512700645414) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3309863) (lf 936853188714823740) (lf 1597579)) (node (lf 1035923583015338118) (lf 13825515598) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 15436021862) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 8191093037137563779086) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11142328842871013457958) (lf 95668115193886) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 100949364644900102929465358) (lf 1022405086409916438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 140750105313300) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650327059) (lf 810734803405406238) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319140) (lf 126455380754476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775720983) (lf 1022439173015715888) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 7969822190140798730272) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966595743) (lf 918833289090400308) (lf 14966595743) (lf 14966595743)) (node (lf 140200551768223) (lf 1035953265466703926) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 6789041407241773760524) (lf 16980353229) (lf 16980353229)) (node (lf 141304358756543) (lf 1153030367398641702) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 319495) (lf 3473719) (lf 140751448555600) (lf 319495)) (node (lf 11879653541) (lf 1144031962157006934) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 15638241481) (lf 7969822180245194080270) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384938639) (lf 927828392710619166) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 1022408385615937568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936145) (lf 6936768487716607623190) (lf 17248936145) (lf 17248936145))) (node (node (lf 2214797333) (lf 783720902222528556) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 117659421818926) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 140752723574840) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 140750240350240) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843072142) (lf 1144013270325116980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13356277955) (lf 138550948364346) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 1153011673955860492) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 972881984928546864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 3227973) (lf 8191345275000580702288) (lf 1187975)) (node (lf 11745452171) (lf 1106040) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1022405085873045518) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 8117504219226196017166) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 783720901215895596) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1022413883442593828) (lf 14027448465) (lf 14027448465)) (node (lf 1153052362061512880) (lf 8191201127926667378710) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1794207) (lf 1035922481355735084) (lf 1794207) (lf 1794207)) (node (lf 105016045559987) (lf 1144013269854765108) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549287205854838808) (lf 140754334220348) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1040507) (lf 6789194542823244169252) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 8926462006) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 119860592590926) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 8117414170323392626744) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 8117504242315940200504) (lf 548899)) (node (lf 30239724216359) (lf 981896878013235276) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1035945570093285462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1144040758250029158) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 124805710135316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941709) (lf 140748226035732) (lf 1941709) (lf 1941709))) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 918828890037256236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 1044959919260631078) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 6789149504627947126816) (lf 2023603) (lf 2023603))) (node (node (lf 120958896832652) (lf 1035923580867362862) (lf 120958896832652) (lf 120958896832652)) (node (lf 12685107381) (lf 9372080995515052818484) (lf 12685107381) (lf 12685107381)) (node (lf 191321265094732) (lf 1022439175163199568) (lf 191321265094732) (lf 191321265094732)) (node (lf 9445872513899808129212) (lf 855785095410679846) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 140750240579644) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 17046683768) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 8191102044336818536462) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11611021453) (lf 3277149) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155307) (lf 98966650126366) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 828744801452490774) (lf 114912858300559) (lf 114912858300559)) (node (lf 2089199) (lf 6493974572352735019030) (lf 2089199) (lf 2089199))) (node (node (lf 84023517546404981246148614) (lf 837756401169678366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512781245968695334) (lf 9298194935630231552044) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 103367511432038939215151174) (lf 846777891659677752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 1153022670414479392) (lf 2072821) (lf 2072821))) (node (node (lf 105014166282383) (lf 12080685108) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 138546787582006) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232909938719) (lf 828739301008375820) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106302) (lf 6936804530807277813808) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3440955) (lf 7969930296323065118788) (lf 1368199)) (node (lf 15637815465) (lf 1035947770123173978) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1022418279878557708) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1153022669206519822) (lf 893027) (lf 893027))) (node (node (lf 113811198828687) (lf 3309929) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 117658348077086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1022420480244023328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709681) (lf 8191147084731138834454) (lf 15906709681) (lf 15906709681))) (node (node (lf 5972959257) (lf 837764092583575557) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 119858445107246) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 882808887701962812) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 1153035864554209312) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297054836638023696) (lf 112159112134710) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161600707) (lf 113263388508236) (lf 14161600707) (lf 14161600707)) (node (lf 140202699514015) (lf 7231916387398939181068) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 8117450194722365145136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3227975) (lf 1153042465382170712) (lf 1187973)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (node (lf 59929625468941) (lf 1022418280012775438) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1022424878559035428) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 999903580947988502) (lf 958547) (lf 958547))) (node (node (lf 1794187) (lf 1135001673158066220) (lf 1794187) (lf 1794187)) (node (lf 105015911276715) (lf 112162266251316) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 127558584090728) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 1153018272636338212) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 138547525812278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 13825409102) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 1153035863212032012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 936853188446388280) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 7969876246530466807864) (lf 155653)) (node (lf 125905692565667) (lf 981886982274367546) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1035941172046774350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 104463134261262) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1384593) (lf 3408207) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 125353252028516) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1022424877082640398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 1153049057485979662) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 11543167020) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 140752723410980) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 8191291199919214952470) (lf 811091) (lf 811091))) (node (node (lf 981886983952547978) (lf 95666571755566) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 4094124085) (lf 963869284357554228) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185290) (lf 1022439174357893188) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 14020088513050675347548) (lf 8117414159328276348964) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597573) (lf 3195173) (lf 1153040264211398712) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1026932874152804428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 139652607492186) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 7674566188674247294990) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 3227993) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 1144052852743716988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 15235268628) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 936849882931986452) (lf 16980484301) (lf 16980484301))) (node (node (lf 1728659) (lf 9060139013) (lf 1728659) (lf 1728659)) (node (lf 101716973740197) (lf 963864886311043116) (lf 101716973740197) (lf 101716973740197)) (node (lf 134154915823812) (lf 1022420481317765168) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859763) (lf 7674638256163890004000) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 1144009971790233646) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 117655797940278) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810651) (lf 1044959923018727518) (lf 1810651) (lf 1810651)) (node (lf 1720444884832141406) (lf 8560118003799113007142) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 565253) (lf 3309873) (lf 8191345264005464424508) (lf 565253)) (node (lf 3825606697) (lf 14362402902) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 9372081023002843512934) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757368004648) (lf 8191147080333092323342) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 25840603766799) (lf 3391845) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 9297996769550045495326) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 1022425977131155478) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 8117288050842128351254) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 10603446279) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1022425979412856888) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 882809991307231264) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 1035926879268028468) (lf 12819095695) (lf 12819095695)) (node (lf 3825606689) (lf 117660227125306) (lf 3825606689) (lf 3825606689)) (node (lf 52232641437727) (lf 6125039685380314759180) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249059068) (lf 855787295105056816) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 204817) (lf 3375425) (lf 8117504250012521594950) (lf 204817)) (node (lf 3959808043) (lf 15301640197) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 990896381156360206) (lf 909387) (lf 909387))) (node (node (lf 7600842271574514024582) (lf 3457387) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719401) (lf 126454441230366) (lf 3288719401) (lf 3288719401)) (node (lf 12396576851988690042896) (lf 1022431475360464928) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248886961) (lf 7674674279463350894614) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416458905) (lf 963864887317676076) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 139649654702126) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571222) (lf 972880880249536572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 8560289137286418513952) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 119855827861558) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 138552156323916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1144036915261587614) (lf 7231952416195958210572) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178765) (lf 8191345257408394657840) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286727) (lf 3277079) (lf 1153029269094957112) (lf 286727)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 9371927891819419615318) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 6789077437138304417806) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646761) (lf 3211601) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1144039658604183652) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1022439170734014478) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 972859988789870612) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 846767996055027750) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1153042460952985622) (lf 2023669) (lf 2023669))) (node (node (lf 1548429) (lf 963865986695086126) (lf 1548429) (lf 1548429)) (node (lf 68723570860085) (lf 12080578612) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853195) (lf 1022435875957178438) (lf 14832853195) (lf 14832853195)) (node (lf 114852565098911132447113276) (lf 8560280132286187012132) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597575) (lf 3211559) (lf 1153043562746331192) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1144026464598868044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 15301804132) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 8560009904213916385294) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 9297933719155262193694) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 124809065988116) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 140749836845076) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243022085866012676) (lf 126452897726469) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 846777897163571364) (lf 981879284820557868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775721043) (lf 1022431476434206768) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389599349) (lf 855785095008026656) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829783) (lf 837768495663366196) (lf 10805829783) (lf 10805829783)) (node (lf 105015911243935) (lf 983094) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 8560136018197622521894) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1105927) (lf 3359031) (lf 990900782424096838) (lf 1105927)) (node (lf 11879653543) (lf 1135024762902249558) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 7231952417295469838350) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370651179753903570950) (lf 3408231) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 113260301500446) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 1044959918186889238) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248936169) (lf 8191093041535610290198) (lf 17248936169) (lf 17248936169))) (node (node (lf 2214797335) (lf 86870479274014) (lf 2214797335) (lf 2214797335)) (node (lf 8120639543) (lf 9371783754641110941742) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 1022439173552586808) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 990896382364319776) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606218043535) (lf 1135006071070359604) (lf 122606218043535) (lf 122606218043535)) (node (lf 175925618933792) (lf 125356808634426) (lf 175925618933792) (lf 175925618933792)) (node (lf 122610245099727) (lf 7674566187574735667212) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260675) (lf 8191201142220318539824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3547567) (lf 1153043563685855302) (lf 598041)) (node (lf 11611234443) (lf 15436128358) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 140752723214348) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 1153029266276384782) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 6862972516317008347180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010118275088) (lf 1044959918857977888) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1153052362330144944) (lf 8560117995003019984918) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1302675) (lf 11543085063) (lf 1302675) (lf 1302675)) (node (lf 1414197357230645290) (lf 963869282075590708) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 1777753) (lf 1044959920737026108) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 855775199671664676) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013854883) (lf 125353386082358) (lf 12013854883) (lf 12013854883)) (node (lf 13758931139) (lf 117661569302606) (lf 13758931139) (lf 13758931139)) (node (lf 811043) (lf 8191183108030599725068) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 855787295641927736) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 8191246182614638837816) (lf 548875)) (node (lf 8412526040113556504708) (lf 102263642062906) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 138552827412566) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 8117243010447808053262) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5033287691) (lf 3359063) (lf 5033287691) (lf 5033287691)) (node (lf 97318390243469) (lf 1135033558861054054) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 124804636262420) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 104464342319124) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 9297996777246626889772) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 1022425978204897318) (lf 14832787653) (lf 14832787653)) (node (lf 2056439) (lf 6789140497428692369440) (lf 2056439) (lf 2056439))) (node (node (lf 14832377997) (lf 1026916381478387758) (lf 14832377997) (lf 14832377997)) (node (lf 8389107757) (lf 9371981916323250487348) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 140752723689542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 8560081975002093977638) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3326247) (lf 972881985733853244) (lf 1335443)) (node (lf 1384489) (lf 13825531982) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 138553901154406) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 1153011674090078222) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988683) (lf 3490139) (lf 11610988683) (lf 11610988683)) (node (lf 11142328842871013457934) (lf 9297942726354516951070) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100949364644899552838074382) (lf 1022407285433204758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 120959030493204) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 86870344515614) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574692) (lf 11543707692) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8117396142730743578656) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357582479) (lf 927840488345157684) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 125352379449398) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826911) (lf 7674485122781442850828) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 1153035864956862502) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 581639) (lf 3522871) (lf 999920076306759772) (lf 581639)) (node (lf 12416524453) (lf 14630821978) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1022407284762116108) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 8117396132835138928654) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198713999) (lf 3178857) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 9298086841542593069086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 1022413883174158368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040730801) (lf 855780696290361366) (lf 16040730801) (lf 16040730801))) (node (node (lf 3825410069) (lf 810742499852582956) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 8412679163596036030510) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 104466221916220) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1144013269854748679) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 139650460008506) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 6789194529629104635916) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 999903582692818992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3342661) (lf 1153043564356943952) (lf 1253511)) (node (lf 12550758563) (lf 16912449541) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 1022407284896333838) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 8191291195521168441358) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3539315) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 9297942734051098345516) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1022418281489170468) (lf 14027432137) (lf 14027432137)) (node (lf 1153051262549885104) (lf 1153024868766679062) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1532051) (lf 94566926450732) (lf 1532051) (lf 1532051)) (node (lf 105016045559979) (lf 102266661453876) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495359512) (lf 124807724646468) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 6936768495413189017636) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 8053506055) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 9371927887421373104206) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 990896381022142476) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 8191201146618365050936) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 8191291218610912624696) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 13690830853) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 125358956118106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 6493974567954688507918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 138547391594616) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 124806381305876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941677) (lf 104464745021460) (lf 1941677) (lf 1941677))) (node (node (lf 1237139) (lf 3441023) (lf 1237139) (lf 1237139)) (node (lf 93091568025198314593337364) (lf 9298077842039919706156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482309) (lf 140752723427366) (lf 16443482309) (lf 16443482309)) (node (lf 2056419) (lf 855775199403229216) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 95666438078510) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 12482723894) (lf 139100906021045) (lf 139100906021045)) (node (lf 191323345494106) (lf 1044959922079203408) (lf 191323345494106) (lf 191323345494106)) (node (lf 9335178535360133824700) (lf 7231952430489609371686) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3408175) (lf 1153029269363392572) (lf 1089541)) (node (lf 7046766631) (lf 981902375571374166) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 139654889193596) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755017) (lf 1153012773601722382) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758505101) (lf 3342685) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510351) (lf 810734802398773278) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945543) (lf 1022418280549646358) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958095) (lf 6789122477532624715798) (lf 1958095) (lf 1958095))) (node (node (lf 118208171548823) (lf 918821194462494750) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512781245968695318) (lf 9371981911925203976236) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038939215151126) (lf 1022420481854636088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 855787294031314976) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 12080021511) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650795946142) (lf 139646433427510) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364451407) (lf 882782497342128140) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099733975230) (lf 855785096081768496) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1630343) (lf 3473723) (lf 8560226106682844512324) (lf 1630343)) (node (lf 15637881001) (lf 119855828107354) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 846753702403866636) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 855787292823355406) (lf 1007725) (lf 1007725))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 9371909846634584522782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 124807321747488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248919761) (lf 1153018271696814102) (lf 17248919761) (lf 17248919761))) (node (node (lf 5973155865) (lf 837764097616855084) (lf 5973155865) (lf 5973155865)) (node (lf 12416614568) (lf 125356003328046) (lf 12416614568) (lf 12416614568)) (node (lf 135804653068439) (lf 1022424880169648188) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 8191327234213792120864) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805829785) (lf 112159246352438) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530088654) (lf 7674638245168773726220) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227913) (lf 1153029268558086192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3260743) (lf 1153043564893814872) (lf 1253509)) (node (lf 33538124898341) (lf 17046741118) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 846754801915494414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 8191345238716696985614) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3424633) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 98967589650476) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1022425978070679588) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1044939577221775382) (lf 958515) (lf 958515))) (node (node (lf 1794235) (lf 1144008871808172037) (lf 1794235) (lf 1794235)) (node (lf 12819325107) (lf 8412634130898297126964) (lf 12819325107) (lf 12819325107)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 6936804524210208047140) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 139646903238710) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 138552290541646) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 1153043559793541132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 990896383974932536) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 8117450199120411656248) (lf 548869)) (node (lf 125906229436579) (lf 981886982408585274) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 9298194954321929224270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 999877188910219278) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646737) (lf 3440975) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 125353386246244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 1022425976594284558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 720658405899026452) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 7527109346167288709164) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1022413883576811558) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 1153035863883120662) (lf 811059) (lf 811059))) (node (node (lf 1319053) (lf 837765197128482862) (lf 1319053) (lf 1319053)) (node (lf 4094124077) (lf 119858847760436) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388745191374922) (lf 1044959921273897028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14020088513050675347516) (lf 1153024869706203172) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1138823) (lf 3260709) (lf 8191345261806441168952) (lf 1138823)) (node (lf 127005338443943) (lf 1035940071326973957) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 9371972930014716657754) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 7969714093854136991758) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3277145) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 1144052852877934716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 124807723646996) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484269) (lf 972878680487821332) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 117656670355463) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 9371909854331165917228) (lf 103915996995749) (lf 103915996995749)) (node (lf 134155184259268) (lf 138001461411888) (lf 134155184259268) (lf 134155184259268)) (node (lf 1728691) (lf 8191147090228696973344) (lf 1728691) (lf 1728691))) (node (node (lf 1288081172622204950) (lf 1144009971924451374) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 16980091061) (lf 14630469686) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 140752387334238) (lf 139103053766861) (lf 139103053766861)) (node (lf 1720444884832075870) (lf 1153022670817132582) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1155205) (lf 3375413) (lf 1153042463503122492) (lf 1155205)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1144052852273938552) (lf 14564335817) (lf 14564335817)) (node (lf 13282128667113555558440) (lf 1153018271159943182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 3424613) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458762415) (lf 112160789856286) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439695047) (lf 1022431474689376278) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 8560009908611962896406) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191877664902) (lf 10604306462) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 11677384750) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1022431476971077688) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 891817190561988640) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966579343) (lf 1035926879402246196) (lf 14966579343) (lf 14966579343)) (node (lf 175925887434800) (lf 963872582892437562) (lf 175925887434800) (lf 175925887434800)) (node (lf 69825364418591) (lf 6493974566855176880140) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 7231970450385677025328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335889) (lf 3408193) (lf 1153035867104346182) (lf 335889)) (node (lf 11745468587) (lf 15301910628) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 1022435872064864268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 999903580411117582) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3539307) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 10604183582) (lf 3288719377) (lf 3288719377)) (node (lf 12396576851988690042896) (lf 1022435873407041568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15638077617) (lf 7969822184643240591382) (lf 15638077617) (lf 15638077617))) (node (node (lf 14563942553) (lf 981879285827190828) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 9371972905825460846638) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 990895278759051324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 1153043561135718432) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 1089590) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 139651667968076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 7674674273965792755724) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1153042462697816112) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 7674737348549831868472) (lf 548871)) (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 125358687682646) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 6936651389728249266190) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1144039658738401380) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1044959917650018318) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 999881586956746772) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 102266124582956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569923) (lf 1022420480646676518) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 8560289131788860375062) (lf 2007267) (lf 2007267))) (node (node (lf 1810573) (lf 981880385204600878) (lf 1810573) (lf 1810573)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 1022439174492110918) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 1153049058962374692) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3227943) (lf 882809993186279484) (lf 1204363)) (node (lf 1035920284480454790) (lf 963883579015348302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 138553766936676) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 1153009475066789902) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 7527055295275178770462) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 127558583386132) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 104466221596692) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243022086067363844) (lf 774706006386376734) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9002857885867424759972) (lf 9371927868729675431980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1022435874480783408) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 7231952427191074488352) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805829775) (lf 837768495797583924) (lf 10805829775) (lf 10805829775)) (node (lf 140200551866543) (lf 16912449590) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810637) (lf 5903597691702104670220) (lf 1810637) (lf 1810637)) (node (lf 141304358953151) (lf 1153024869840420902) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 122887) (lf 3408183) (lf 999907981678854214) (lf 122887)) (node (lf 12416524455) (lf 1144031961552699397) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 124803965157388) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7305739393590442262542) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723237347941498886) (lf 3424615) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 8412643126002923978782) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 140752723296278) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040927441) (lf 6789149499130388987926) (lf 16040927441) (lf 16040927441))) (node (node (lf 3825410071) (lf 1134993976576671774) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136297) (lf 112161863598126) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 1044959920468590648) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 999903581619077152) (lf 8523800679) (lf 8523800679))) (node (node (lf 122608365592727) (lf 1135006071204577332) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441184869865881632) (lf 126456320278586) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 140202699612375) (lf 1153009474932572172) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 1153024870511509552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598057) (lf 3178821) (lf 1153049061244076102) (lf 598057)) (node (lf 11745452195) (lf 15436144742) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 124804099375118) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288176133264657432618) (lf 8117459183229922230286) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 7895990184446622285868) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 140752723378208) (lf 14027448525) (lf 14027448525)) (node (lf 1071986469257216176) (lf 1153022669743390742) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1302667) (lf 11543830572) (lf 1302667) (lf 1302667)) (node (lf 11585104750433446281258) (lf 12080037940) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526426882121) (lf 140750105632828) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496542763149099064) (lf 8560036937906308562980) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013887651) (lf 126452763508790) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 9298122896727891165262) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 7674692312553558081592) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 1153030368606601272) (lf 286739)) (node (lf 8412526040113757855876) (lf 1135009369605242938) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 139652339056726) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 8191029986742780477454) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 1135033558995271782) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 124805307432980) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941733) (lf 972865486348091412) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 1022431475763118118) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 855774099891585056) (lf 2023651) (lf 2023651))) (node (node (lf 14832607393) (lf 1026916381612605486) (lf 14832607393) (lf 14832607393)) (node (lf 68723570810925) (lf 1135006070466347060) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 140754334302278) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 1153018272770555942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3375405) (lf 999903583498125372) (lf 1597587)) (node (lf 2751782949) (lf 1035941173053407310) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 139653412798566) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 6789149494732342476814) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 3539291) (lf 13758472331) (lf 13758472331)) (node (lf 11142328842320922066958) (lf 810734797969588254) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912858300615) (lf 1022408384944848918) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 17181425684) (lf 7449731119) (lf 7449731119))) (node (node (lf 84022336846697872777953286) (lf 86870478733342) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675520925860) (lf 138550008840236) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 140752723509296) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564533) (lf 8191183119025716002848) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282391) (lf 981883683873701940) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796044462) (lf 126451891093558) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909938767) (lf 1152999579327774732) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204310257855) (lf 1153040263003439142) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3359035) (lf 140752253861980) (lf 1171591)) (node (lf 15637749925) (lf 14630838362) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1022408384273760268) (lf 13758980291) (lf 13758980291)) (node (lf 1049465172316979368) (lf 8191183109130111352846) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955787) (lf 3228009) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 9371873817837565493278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1022418281220735008) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248919785) (lf 7231916392896497319958) (lf 17248919785) (lf 17248919785))) (node (node (lf 5972893717) (lf 810742499986800684) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 8486466139891008454702) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 124807321976892) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1153030366995988512) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846489) (lf 1144013270459334708) (lf 2214846489) (lf 2214846489)) (node (lf 14161584323) (lf 1135009369001230394) (lf 14161584323) (lf 14161584323)) (node (lf 122609976598687) (lf 6936768482219049484300) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 140750240481328) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3162439) (lf 1153049061915164752) (lf 1384583)) (node (lf 12550758539) (lf 16912523388) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 1022408384407977998) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941675) (lf 1153035863346249742) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 9371729710346070769708) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 846766896543399972) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 936853186164686870) (lf 974965) (lf 974965))) (node (node (lf 1794195) (lf 94567060668460) (lf 1794195) (lf 1794195)) (node (lf 12819341499) (lf 9297996781644673400884) (lf 12819341499) (lf 12819341499)) (node (lf 1549304248486395928) (lf 124808529952848) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007675) (lf 855780697229885476) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 9060679734) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 125358150811726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140750240186380) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 1153024871048380472) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 8560226100085774745656) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 13691297868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 126458467762266) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 6789122473134578204686) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1171595) (lf 3539287) (lf 1171595) (lf 1171595)) (node (lf 130303739076749) (lf 138547525812344) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 124806918242324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 846773490995822612) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 113261241024556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269854691524) (lf 140754334040102) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056403) (lf 6789194540624220913696) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 95666572296238) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107373) (lf 13690830902) (lf 12685107373) (lf 12685107373)) (node (lf 191323345494092) (lf 1022439175700070488) (lf 191323345494092) (lf 191323345494092)) (node (lf 2089087) (lf 7305739406784581795878) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3457327) (lf 1153030368875036732) (lf 106501)) (node (lf 3288670245) (lf 14362001413) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 9371981942711529554020) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 6936768483318561112078) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758734477) (lf 3162463) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155303) (lf 10603642910) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 846759199962005526) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958063) (lf 6936696430122569564182) (lf 1958063) (lf 1958063))) (node (node (lf 118208171532435) (lf 927828393717252126) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 1135001672419835948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 104465953480760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007269) (lf 8117414157129253093408) (lf 2007269) (lf 2007269))) (node (node (lf 10671546511) (lf 12080701492) (lf 10671546511) (lf 10671546511)) (node (lf 4094107697) (lf 112162668904506) (lf 4094107697) (lf 4094107697)) (node (lf 52232909873183) (lf 5903633720499123699724) (lf 52232909873183) (lf 52232909873183)) (node (lf 9445881521099197104318) (lf 8117396151526836600880) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 204807) (lf 3506491) (lf 1153035866970128452) (lf 204807)) (node (lf 1400875) (lf 1135026961925505114) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1022420478901846028) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 8191201123528620867598) (lf 893003) (lf 893003))) (node (node (lf 7600770206283894702214) (lf 3359083) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 119857371365406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 138001461280800) (lf 1712209) (lf 1712209)) (node (lf 17248919729) (lf 6936804516513626652694) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805780631) (lf 837764092583575559) (lf 10805780631) (lf 10805780631)) (node (lf 12416614552) (lf 126455514972206) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 891816086956720188) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1153040262600785952) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521290481808) (lf 113258623778870) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 119860458373196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 1153018271025725452) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3293511) (lf 1153049062452035672) (lf 1384581)) (node (lf 33538393350181) (lf 17046757502) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1022420479036063758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 1153042460416114702) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3449251) (lf 10805715087) (lf 10805715087)) (node (lf 3557187603) (lf 9297969755648862617644) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 1022431475628900388) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 140750240268310) (lf 974947) (lf 974947))) (node (node (lf 12550660243) (lf 1144008872278605868) (lf 12550660243) (lf 12550660243)) (node (lf 12819325099) (lf 113261777895476) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 1022431477776384068) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 855785095276462116) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414894044026257412) (lf 139647037456438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 139651802185806) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 675618010907705358) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 999903583229689912) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 8191237175415384080440) (lf 90119)) (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 9372081009808703979598) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 140747017977870) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1384601) (lf 3457359) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1135032459349426276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 1022431474152505358) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 828744798566531092) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 7600896322462261133356) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1022418281623388198) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987))) (node (node (lf 1548449) (lf 918829990421299246) (lf 1548449) (lf 1548449)) (node (lf 8389107771) (lf 125356405981236) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844703002698) (lf 140752723673156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020088513050675216444) (lf 1153030367264423972) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1204359) (lf 3309861) (lf 8560280143281303289912) (lf 1204359)) (node (lf 127005338427555) (lf 1035940073541779532) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 9372081016405773746266) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 8117288046444081840142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3293529) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 6862963501421172195358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 124807857881108) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906480301) (lf 990893079265738772) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243006692703223812) (lf 1089543) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 119858310889516) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184308420) (lf 1022424879364341808) (lf 134155184308420) (lf 134155184308420)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1288081172622204942) (lf 98964972421172) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 16980091053) (lf 15301640246) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 140754334498910) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 855787294433968166) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1351813) (lf 3424565) (lf 1153043563014766652) (lf 1351813)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 124805308178464) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 6936804512115580141582) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 3457381) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 7896134291938117009438) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1022435872735952918) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 1153009475603660822) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 1035914784774340638) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 102266258800686) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653084887) (lf 1022435875017654328) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 936853186835775520) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966841503) (lf 98964972961844) (lf 14966841503) (lf 14966841503)) (node (lf 175925887434784) (lf 119859250413626) (lf 175925887434784) (lf 175925887434784)) (node (lf 69825364353055) (lf 6789122472035066576908) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195139) (lf 7674692308155511570480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3440961) (lf 1153040265150922822) (lf 598033)) (node (lf 11611234467) (lf 15301927012) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1022439170599796748) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 1044939576684904462) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 3288703017) (lf 138549069316126) (lf 3288703017) (lf 3288703017)) (node (lf 1513254010252525584) (lf 1022438072430329888) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 17248690353) (lf 8117396137233185439766) (lf 17248690353) (lf 17248690353))) (node (node (lf 14564139161) (lf 11543085061) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281258) (lf 1135002771931463726) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9076798002144061472918) (lf 999902478013808700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 1153049058693939232) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013838499) (lf 1105974) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755716) (lf 1026932873280389196) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 7969822179145682452492) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1153043562209460272) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 7969885253729721565240) (lf 155659)) (node (lf 8412490009117514285188) (lf 1026922978548154426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 126458199326806) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 7305586271203111387150) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3260753) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 126452763656294) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 140752723230734) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 140747554865172) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 8486340038001930223660) (lf 1482805) (lf 1482805)) (node (lf 14832836819) (lf 124807321796646) (lf 14832836819) (lf 14832836819)) (node (lf 2007251) (lf 1153043560464629782) (lf 2007251) (lf 2007251))) (node (node (lf 1810621) (lf 11678031918) (lf 1810621) (lf 1810621)) (node (lf 4094074925) (lf 139650057355316) (lf 4094074925) (lf 4094074925)) (node (lf 14967070923) (lf 1044959921408114758) (lf 14967070923) (lf 14967070923)) (node (lf 141304224653501) (lf 6789194543922755797030) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3260711) (lf 891817192441036860) (lf 1335435)) (node (lf 1035923583082487942) (lf 981897977524863054) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 139653278580836) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 855774098683625486) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 8043564129339985739806) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 17181728788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 990895278289027092) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 783713205641134110) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 125355869110316) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232775721031) (lf 1022438073504071728) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 7674674284960909033504) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819112095) (lf 918833288956182580) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 17046683702) (lf 140200551866527) (lf 140200551866527)) (node (lf 2072797) (lf 6493893502061884063756) (lf 2072797) (lf 2072797)) (node (lf 141304358887615) (lf 936853187238428710) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 188423) (lf 3424567) (lf 140750777466950) (lf 188423)) (node (lf 15637749927) (lf 1144031962022789206) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 15638257833) (lf 7674674275065304383502) (lf 15638257833) (lf 15638257833))) (node (node (lf 81605370723245044590043142) (lf 3457383) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 8486430102297896402974) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 1022407286104293408) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040927409) (lf 1153012774138593302) (lf 16040927409) (lf 16040927409))) (node (node (lf 5972893719) (lf 783720902088310828) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 140749837197368) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 1044939577892864032) (lf 8523800663) (lf 8523800663))) (node (node (lf 122608365592719) (lf 1144013269854748677) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 12483231802) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 855774098549407756) (lf 140202699612367) (lf 140202699612367)) (node (lf 3416479) (lf 891817191635730480) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3195205) (lf 8560262142076933308496) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1089656) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 1022399588314824718) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 95669054717996) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 1022408385884373028) (lf 114912858316945) (lf 114912858316945)) (node (lf 1153052362329948336) (lf 855787293360226326) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1532063) (lf 1026915281966759980) (lf 1532063) (lf 1532063)) (node (lf 1414197357163462698) (lf 1135006070465806388) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 66526426882073) (lf 140752723607612) (lf 66526426882073) (lf 66526426882073)) (node (lf 1024123) (lf 1153012775078117412) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 126452897726518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 9371909873022863589454) (lf 15369543875) (lf 15369543875)) (node (lf 1892579) (lf 855787292689137676) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 7969840217733447778360) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 7969930289725995352120) (lf 548883)) (node (lf 1368103) (lf 1144016568860000314) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9371972927815693402198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 8559964868217642598414) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3424599) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 1144040758115811430) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 124805575901204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2072813) (lf 999887084514967572) (lf 2072813) (lf 2072813))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 112161729380396) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482329) (lf 1022435873809694758) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 8191093047033168429088) (lf 2023635) (lf 2023635))) (node (node (lf 14832607373) (lf 1035923580733145134) (lf 14832607373) (lf 14832607373)) (node (lf 103916399665325) (lf 1144013269855305780) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 1022435876628267088) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345000124) (lf 6936804525309719674918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1044939579771912252) (lf 1597603)) (node (lf 3288670247) (lf 113258758340686) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 16912449656) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 7305658328797149446158) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3244381) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 7600869293167915466782) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945547) (lf 1022413882503069718) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958119) (lf 140752387293204) (lf 1958119) (lf 1958119))) (node (node (lf 84023517438318590189256710) (lf 837756401035460638) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 140754334122032) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 8560118000500578123808) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 12080021509) (lf 122606352326807) (lf 122606352326807)) (node (lf 139650796044446) (lf 1144040757645852726) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451415) (lf 720652908340871180) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106334) (lf 8191345251910836518950) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1237127) (lf 3391803) (lf 140752388079710) (lf 1237127)) (node (lf 12416589993) (lf 1026940570868416602) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1022413881831981068) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 8560117990604973473806) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 3260777) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 8043744273325080887326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 846764697520144416) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906709713) (lf 7674638250666331865110) (lf 15906709713) (lf 15906709713))) (node (node (lf 3825475609) (lf 94566925910060) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 963865985822670894) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 138001461510204) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 8191291205416773091360) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846481) (lf 102263507337270) (lf 2214846481) (lf 2214846481)) (node (lf 13624729795) (lf 9372080998813587701818) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579551) (lf 855780695619272716) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 7674728336952530599984) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3211591) (lf 8191345279398627213400) (lf 1646727)) (node (lf 6862972516324592599178) (lf 16912449543) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 1022413881966198798) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 8191327224318187470862) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1022420480512458788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958563) (lf 990896381693231126) (lf 958563) (lf 958563))) (node (node (lf 1532043) (lf 1135001673023848492) (lf 1532043) (lf 1532043)) (node (lf 12685107371) (lf 9371783757939645825076) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 124809469476958) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7231916400593078714404) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 138547391594550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 126457662455886) (lf 1630279) (lf 1630279)) (node (lf 64328477483045) (lf 1153030365653811212) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326223) (lf 891817192172601400) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1153035866164822072) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 13690830855) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 14630715482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 6936696425724523053070) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3178841) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 139646903238776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 103360737280020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 104465416192020) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960776290500) (lf 1022418282294476848) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056371) (lf 6936768493214165762080) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165847) (lf 1135002772535476270) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091067) (lf 13825065014) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 1044959922616074328) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 7674674288259443916838) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 172037) (lf 3522863) (lf 1153035866433257532) (lf 172037)) (node (lf 3825541157) (lf 14362386518) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 9372081021903331885156) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 855780695753490446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 86869472100382) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1022420479572934678) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 855771900197208086) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 981871589245796382) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512781245968597014) (lf 9372080991117006307372) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 103367511432038389123694614) (lf 124807321944120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 8191201133424225517600) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095703) (lf 1026919680013271092) (lf 12819095703) (lf 12819095703)) (node (lf 4094107681) (lf 8043708259921224646714) (lf 4094107681) (lf 4094107681)) (node (lf 69825364451359) (lf 6493929530858903093260) (lf 69825364451359) (lf 69825364451359)) (node (lf 9408965512754617893054) (lf 8560118009296671146032) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335879) (lf 3522875) (lf 8560262135479863541828) (lf 335879)) (node (lf 3154485291) (lf 1144034161046044762) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1022424876948422668) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1153024868229808142) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3391851) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 9371927861033094037534) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1022424878290599968) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906513073) (lf 855785094336938006) (lf 15906513073) (lf 15906513073))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 11677925422) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 936852083230507068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654554501334) (lf 8191345248612301635616) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1335331) (lf 113258757996598) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 126457528238156) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088606) (lf 6936804511016068513804) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293449) (lf 1153035865627951152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3342663) (lf 1153043565162250332) (lf 1646725)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 104463134908430) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 8560289127390813863950) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3473785) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 9371756731943835041836) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 1022435873675477028) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 8191246163922941165590) (lf 974931) (lf 974931))) (node (node (lf 12550660235) (lf 810743599364210734) (lf 12550660235) (lf 12550660235)) (node (lf 9224227824150620029098) (lf 8486430114392524308532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961290) (lf 1022435875822960708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 8117396144929766834212) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 918836587491065914) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687948871) (lf 8486529207877977800782) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678058756990325784612) (lf 720654007852498958) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277077) (lf 140750240546872) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p34474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480645087fb920a1fea8ffc59717c947f63f287d8a3f7165c51051f9822604da8fbd1f717fa16d460a51f78b6e16ec5f551f5984647ce5f885c1181147c60b0813ea3df30ec61085b7182547b620d84daa3d70cec48d884f91fa213a8f4c73511df23f44778708914723d445151e7902e479648187eea3c7228c47a881aa3c309841c29126a3bf222c3f2c9050fc936ae0b28d958212023268ecdab1a3a185c6ca51dd81720a928edc04f100e04da8ecc8230fb1475e854884c8fbb1f7409388e70ffd445e0379117114947468e887daa3ab10c40ac857509d6474e45191d191ea22328e7c06f0fba239c4528574a39b0c3c1ac51cb95162a3404651c9820202328e3d08b078947160b3808ca38709841c6836aa3830bb48dfc6bd05b146f63bb85af210946d61b591b50b0d149e11e81f68a3f147c3878526a377099c01c51b987b20f4428e51b786160c248a3514d8ef21b1c8a651b590be21ac45a51b38ef21d6435f87b8a3631dd48b551a18eae4682891c77b0b42448a851c7770e72428a8d7c10903b9462e8c587b8912f23f444b50818a0242028d6c10d011946ae435885ea3532144467c8e9119d245617082b28f43245442a83678ee21e843808366a34f430448351278eea449a868c775211e0da433590d0a257179c89551a58e9a1aac3cf51a381fe03728d0c1330681467e1ff8618a33b0fac01c519b84ae0d8a8ccc4ed09a9465e221808ca32b0e7c3be85af0d2e42128c9d11700dd4646224808ca31f13ec29d47d58faa20d28c6c6990dd1462e38c837e91c7238c33651898d721eda8c3c69b230b11748ad51838eb61eda484c76f0e9e1e8a3e7c7cf121144de3b9844f0d1e44da8c0c7d5120e1e128bfc26f0d0945f622980d909ad45ee38887250a4145d63539174a2f315ac290517784d20e748bac0bd054922ae48b88aa8f4b1dc43d251738e7216bc3cb51718d621e928b7c6b90f7945b6484890b10c945ae3a887a2a2d31dbc48a89190faa1f3c48388ad0b06160432e86f90f05459e27f8562a2cb046c0a351638e7214828b0c5b10939450628191408acf1df41d787be8ac3159c38b8560a2bf1acc8aec7710ea21e828adc6bb0d09456622f845b0071455e3b8878322ab20fc8a9c7710e9a1aac3d0461d8bce18728a8c5ef0d8210543ae8632a273114c89c514f8f821ee28a6c3ad0f71237e2f785f3045523763ea88dd0cd920ee33682b111be242c41d514b8cda241c48b88dc916717b4388909321ae093c30747d18fa222ca85ec68f0b2e42d62dd8771217a1e0c48387d51156245485a50bd8b76114435887710dea1be43cf90bd0afd452648588aca28f116422a8038a17b42f445651458e4e450e05283db2283048c01c512da25a246a89fc5f10be600e289ec74f0b821e7a440c8e9110144ee27f8564a2731a9c878513792321f3c45689150faa241c2cb87830df215fa89ac7710f4144ce2f687370d3a183a898c26f05b144be05e82a2907f447448a47d38fa620fa896c8fd11990d761ae866ca2570ffc30e5129817a0a9a893c2ff06cd449613182ff06dd1e7e3b8879ea2471ce43c9512182ce0d8a88fc8ab223b245c483483d91d220f288dc83d11d2247288cc05904521b0c86b511791ce1f7288ac3d108310b0602c8621058208aa19ac0470492078c108432b86561c4419a511380b2092c15e8228a2231fec4828818a21f0c0c1bf45478e321c942af45418a82151c393510d8c4e10f487046298bde18a4342510b83c6083c106873f065d44260f1820ea20f095432a51058e820cba881c4b709ed44067a284291e9d43fe87886850ef6060a87ec24b04920a8287dcce1084a338a87cc4c507ae105a87bc1e904ed43ce87990f5083a106c25d83d1092d43d621b8439092d43ce2629082a1e31df41348684a1df059c22490eaa1db011414e848f017d438602c90e0a1d70164126808ca1d30ecc36383b6a1cf163c34250e584ca1a9c871c4570d0943861168037083515462ab85510e4d437e02d843d011943763be83b6a1b717bc3bc87590e4d208e4828822a1ab016486a50d78492435a86cc16303b9435e02c81e30459435611680210119434e02c824b045d21d64818874834f031c0d350d18e0e1612867c269219b063415347a78ee21d443d350cb888e0232864c6590f16431e48387d510aa23ac1b386690e11196632c865f0e120d9c862c8ef11fa2162861c6c909b5430648b8854a17f1dc417f875106de42ac3d050bd8f9e246285dd02d1bde11c4818509f8bca1cd4346909ea1730d141e350b786060cca850c777074e4282306c5ed0c1942d63b886b108a21e7c37f857e90d31f4c43450b38ef6141c2e5845d0b2542c610590af8bda0fcc30950ad8e661a441ca8784a14f1dc485648578ee2429c3ea8907213a215c3e78919215b1e8c3d286f50cae1e1284ec3690df64272855c9192153242c42b50a78ee2215448a83690e021e8a852c2fb06cd428e2d78792a14316bc3cd509f83ea180284ec36b0cbe1e1284dc771115622b43ea87cf120e24643c186570f3d42663b886b304be1e8484bc66d12320d7648588de86b70d74043835aa12b1cac3478784a1270c2411650918e5e0d4c3b4508f8ee60daa846c2e10d660f143d0908b90c6422648b8914a10f1a441c98788a10b1ce43cd508387ae107a840c5a10b25) (ReplayFast.packedGroup 6 0x49c284ec02523d9196e023910a8cb3196c32c508d8ede4272843c7712119365607b91d4922f1d4c8cf490b8ef2462a482c05b21e5240e24091028c37179c30d48fd8eea429247dc04f23f123d62f3920e91e71de490d48f180b24812475c2571b2923a63b8911c91cf1dd48e145278082149a472c76f210d22ce02c88b291c71a9c89448d78ef2453a46ac77122d50dae3ba836a8bf717942fd46198bce18620fec04103f907e602081f883f701040fd41f7808207da1f1c04307c50f9602183e4815b00f405640af807a02ba054c03d015102ae01e80aa816300f40584139809e04e209bc04f026d04d60278134825300fc09440c9809a0322066c04d0199032e02680ca819f0134067421f80a2087a110c05104410876028821c825b00fc09643e780860f9a0ffc04103fd088e0288222825700fc0954127807e049a201c0530805101602984048803014c200440980a61022203c053080d1e8e3b887a29187242c46147e1922e1f82464c9171191224e48b88929097245c425401b91ce006a417c8e7105d209647388248fd3239c3f448c191ce235a3fac8e70fe9223e473888e90f7239c43d47c991ea1f2243cc8f511a921c647a8870905b23d4416480991ea20223fec8f50ff921ae47a887890a721ac429483990d620e240ac86b1029226e460889a9027230440948db91d2238a462c8fd11f5211e47e8846917723f4462486190c222ea439c86110e5236643088da91532184454489190c2224243fc86110fd22fe45f88d8908722fc4214831917e20c2413c8bf104d1f1e48287c690df241443747c592061f1245ec903117920a648188288e1323cc38448e191e21c223f0c8eb0e1119b6472866c8fbf2384336406f8fc201ba3ecc7df00dd1f5e3ec806e8f971f5c037401b8f96006a3e6c7cd00351f263e4801a8f8f1f1c00d485f90be21ac490879ea4ef16fc1b487070ee20dac33587010cca1e7c93ac919115b242c4568586a2e31dc48b8436f8eea0dba1b4c77506d10db63ba836c8f071dbc3c1478b8ede1e2a3c4c76f0f1142563b790948b071dcc2c145878ee6161a2bfc7730afd16063b985808b0b1dcc2c245fd8bca17f22ffc5e50bfd18062f28600a4c7016c931526180aa49828f8c05723e1487e3bc921ea34701548d1521d8bde4872928c4ed24a1492e34c924aa2ef1a9c8bb51c184ca47028b7c77922dd46263bc9188a3071de48c142c184960b0288cc249223142163bb9084a2e71ddc8b9511580b644528b2c05722c944f6358913ca21f1df488750f980b643e2884c24922114436127910ca1db041c876422980b208a2115c059045508b602c822c84630164118441b80b6106a20fc05b083d106602d8418882f016c20b441d80b61072841c05b21051eee3bc87ba8f731de43dc47bd8ef21ef23dbc7790f6d1efe3bc87be845f0164117420f808e083a849c0592125164e3bd8592a1031dec84047978eee1e5a0f7c5f303dd0f762f883dc81bf015406f40e380aa038a319c5ef0c65050602b81408287015c0a1414780ae051a0a2c0570289038602a80e081b7015406d40dd80aa037205fc045017d04fe02b813e8c1f17b430746118bda1842318c5ef0c6118be2f7862e8c5b17bc316420d808e083210ac0470429084602382108427011c10943f580920fd21bfc77d06fd42b63b790ac8c2717b4309479b8eee1e6a3ccc7770f311e563bb87948f271ddc3c9526580aa49925e4c76f1791309e3b78c26a49b011c926522f8d3648ba46fc05911bd3746140827d1ba11f163e2801aa4e710948e8527181b6027c937c0a10d09049603781250ff61f62936c41b0be20f64393526b8cfe09d413987270a17142428580389f233e447dc83371da149a67a08ff507863f32933c199012e02fa30dc6ab0c35499608084b924c1498e25a83d70831498605080dca4bf015402c82d697931dcc3ba8bc8a4bb1a340fa8284a4b730842df8ae6984f1dcc3b88c26a4b32fec2e08c12a3db00c422f91eca4af09a41ce81850549495627f8522a4a72fec2dd8c20a4a31aec927c45309ad493603a80290421492e35d84ed0ddd46063b79180a493179c35787550436186a42ac6b30f431dbc3d047d58faa2152923c7310d121e163b787849093212441bc8e9106d4916427890ca487011c6508cf7062a34ea845d08b078d490613191268f0f1dbc3c350a584c6429291fc6b70dd5447627d85b70b011e863c2911d0f41221e4748886a47b16dc3cf5181a302215291dc91310d20f128aac76f22aa1e1291cc2fb063148de2808524a42701140239212a46b011c919c30307320cca918c5950a4948be022804705da0994151522d85f20d1419c522b8cf61bba914c7250a45489e41e885aa18b43143845225846a34628fec06f23fa02c2911c39d1429484e1349212a44301e403e82f4a43f1ae43dc521d8d6e18ba90dc5d7231148668608862a42f140490ac5a30a49233646688fd1109484e1ce82a6918f23a446347ef809a240c3f780caa4231de43be82c30771483e35586188fb723d43ed806e903f22440ec8861103d474627491d100dd476603791d903ed483639886890bca0cc419781f1070217f43c288c511fa2432905c7ef1206482640b81d8a40f057c0465205857a08aa901c89f100b240c4024d9582c63652476c90b11da1c223eec7dd00dd)) (q (ReplayFast.packedGroup 6 0xe4c5e853a18e824504291539b813e0b3407d81c301b54b4e3ab82ff2191146e380836c86430b3404f938f093612742d585130a361f0c393835b25a60c8c1908305055209da9cac6bb09da114c3c684d709a2102c34c86e304ae03fc9c990f50d0a099c9cd91130f5a18bc9d050f58eee1de43e1478d89da114c35d878d09aa016c3d8840b0d324e3c3e187770e721a149d1849d0f3602641b990f4a71b03ac0748f22a1eb14848a0826d0769437607b80ed1c351386270806709cd1e360e787b108161a6422986bb21b9102e229869909da1aec2f785ed0e421c54205825b0caa10f426a84d1039e4eaa205c7150bde17cc276869908a64e3c35d86ed04ae102c87a80552726073c06a81c909a21e348b59394a2c31acc13187a0a1eb1aec27686990dda102c2f7871508a6135426b938d0f624e8c87a440b88a64eb420584d70f624ebc8b087c2a76310c46cd53afa75a102c12b845309ae1ec42f985ed272e1f0c391870d06b60edc1cd833288171c542f78453099603fc161840b01b645ac04a849aa75b114c26a80ff05864a929d5c7b104b619545ea84430aca125c3e185a50bbd437686e81cf0f621a1416683baa753207c27253a7987218dc61753a5810602041b15167a2ce2f560af8360967b2f5459e838716212f561c9838517a91e3628585628ebf1d348a9912d11e91c4e22993a509ae17b402d938f06b60d8439f808102be1d7c38987190e4a158a389c78d0e261a1416681c321491e362b1871d0d0a0b3493583b48ebf0d6c39f916b0ebe184c191878d0f854e962f684530f621f0c3bb87370d0a0d6c9d2916b0ebe184c191878ca74b17542a88379076d4e8e2d587c2a743095c22987790f621eb426b82c32726102c8b5849b051a025434280db271a4e7e0448360a2d710dc8b5440b84ae016c229938f081602340af9166a73b231448d539b8d0a0ae41da90f105e94e660f081f6a72f0a4c107478d8eee016c936916b0f1a125a9cac0bd09354e4e16180ff05e92bde1c9838707222bda9c8c5ad0a414e3e024804509354e362f887210836175426b81c90ac54e2e3488788a71305740a2538782524e163fd8806a7071acc3cf5381908e0c6a9bfd16d21714df61379340a6f71cac3c353798fd21ffa9bbc2fb07060da29bac2df07954dce3a287a2a6e304cc3ab936aa6df477c056536d8d1e1e229b5c34526d30be419d536784be0aca9b2c18f252d4d8e134839d06fd4d86131908ea6bf1d04393535d8d821d7420a862ca6b707d439a85fca6b30be447753578cd60dba9aac7010f3d4d4e1c588fca6a31acc3d2534f8e761e529a6c26505494d2e13282d8a69303bc058534783ea0c629a2c6c7075a1efa9a1c20b06654d061cc910ea1730e4485c533f88a21ad4259533d8d7e18ca99dc34b0ed11f4e8ac86848cdb1f4c33653398e7e183299bc6910f054cd61fb84b2a6530be43999328a6671ac43d352918d1e4a42998c20b0c1d4cbe10d82b0a65b1d74317532b843649248d4d1a906714ca62f3875511dd4c9e8b487a2a3171ad48c553258e82148a858c73d21614c8e3998786a64309841c69126a63f23143b442b3818e1ad4159531d8fc2241a98dc3370ed14c6634182a4a31f04cc3ab918e8963114406386b509614c5e17f8368a62b05840a2531388a61772988c24d045d45160f680388f5f1ebc3d6914521e14c3e04281dca61b1d04290530b8a42147c39e83f4a61319ac2c3530785c20f12982c4ff0a414c0e88f8582a603058c1b052ff817a066297ec303065d3c1e2e391709cef3c1c0ce8e76a5f7057409f52f984164bde3508612a5eb0e14130836aa5e7231442c52f18a4a0594220857aa5df09a41bf52ed86061c9a975c35306354ba63e8891f0f454b9e3a2872b21354b9634487310f054b8e2d8879aa5c3027c07152df84d2443a96ec27304ea4502940c2010541448e22b9280a10342043399122a5b71d6435f87b6a5b31a9c05e849ca5af1a441c98784a137426c2bf865d0cc61e0c41f879ea5ab09741b752d386f209cc13a914121b54b46435888ca59f195c3cf52cda02a14cc77652cb8ad61d92322c8bf0c894b2641f8784a58f085c1fb8632a58b0bec1c592bca5870f4420b52c18b3e140495fc3f30a494676182919d0a494af63c292bba34e0da295cc0c71cb14ade09f85649eab3d647aa84a91c594ad627f8726a567093c11452b1a29215fa957c3e310e601ba956c69d0e6e1e4a955c72d0bf54aa646488f6a54f16b424b52a5813a036a951c7cf11f14a8608d929f82be04fa94ec72d0c6e1d9a456c45109f622b4465529b85b20b6c136822ca53316542bf529784de0dfa94ad2910b05217e42f9276a527027407151ed8d3e47b2948d11f0f154a3e22e8501251b168c2c9528b848e08e430d52898f8e1fc2943c139100a1f2a942c09d01b94a0e22b859f0b254a062cf927f8a02164a93ec68f0f0547e634f91f8a4f71cac93cc68f0b2e483c88f8782a4e7040407052718d8a460a90dc5b10d461e62907c4fb0b2e4836227857ea40b11442bf51fd823604fa8fcc73d23db0fcc30651d584c60dba8e1c6c50f6d46d644288970a71467e07f80e0a317097c46d44d38cf2134a7dacfb50c2e419a8b5c3d10835453e31b8764a253014c939511d807a47f2885c76f241943ce3ba91b4a1931dbc86450a580aa) (ReplayFast.packedGroup 6 0x33747a79101086610bc7a38f43020e12341e883f50e7a13dc25e84b510f20f8604b80be821f4efc7a4806b0a5215142a68f4d1d7e044c0d18136815b0f8478a804705be188c21080ad0066009c08893cd04aa02340878e2102023d1c2158f430c124f9413c820e821f009c21080470c4609540468111006a029c060810f0a863d142118f430c124f041fa45439d264efc7a486230842150a9eec1210e4d4f360568111005a00cc01a8e9307c23c5402393bf1e92188c03580670842336c66e8f4f220210cc2178f471e86049c3fc91e5279a388404881df27824f748b592c307ea09e414086c1094612d43058f3b019a1a14155837704ed4f360168027020212fc06f808d2586445436182250a9618ba056c3e11e2a4efc7a48421015a3d3c8808433085e3d1c7a193cd04924f8471084bf258644542a5921ca7c33c6c7a7842f1e864404749862300d6019c210809103be0ab496184a3019a1fcc0a187fd1d7e4f560898126a79b44047a784331e8e016c7498047277e3d243118421011a040471085438af6077e9df8f4900d614a42a2854d1e9a3afc08993cc815b0f8478a8047277e3d24311842104aa150c39e85190a2e1d0432a8f431e96493410a8211066a18542158477011a09e40ef8f1b1e8e0404056454387c23c5412a93bf1e92188c2108cdb19ba150c7a284231e86144430493d50e4e079c9f08210a7ab19543ae857a8a874efc7a486230842150c2a5857a8a87188c9df8f490842336c66e93d50a864fac39345438a8615ea9f5c3e11e2a4f86192832327c14f561f08f1504aa4efc7a48cdb19ba4f547a185110c121c9c0f38210a7ab0f8478a82550c46011c86f8e9308563d1c0808e2127aa083413c8091277e3d24311806b00ce108405487e70ffa049c0898ebf27d315342bd53d581220f8478a93bf1e92019c036842119b6337401b81df03c6079c78d8727055a143c2a18f4b083611dc30a80ab27aa087a9f1c60704214f8679d83bd1e550f861f08e92a7b704a400780a887c34fa49f1827f0c464fac9ed83e11e8a108c7a18b1300ae015475f8e21022602449ee53db80d6019c008801527b50f869f193e90c46016c13f93eb16263d0c03583e10ffe4f82056c0ad1c410f86033806d0fd2209405883e103f14fae035806d049e096c78d8f2b03c20c54096864303ed4fa613f806b00ce01b42108f4f220210bc7a183d11d264fa43f380a90162003c0088467024e0fd43ff85f5104a07e29f4d3bf1e923a4c311806b0ffa049c08881131d7e4f9e2a68142a7c74f9c7a1842b1e8e0404710809127c54f9e13f93e3001e024471081011e8e4f969df8f4900d6019c28a8e931e96049c23987ff0fd202c29f1c08304fe188c03580671d2602a43f387fd27c304b4187831506be3caa9efc7e701514f7603580671d264f6e05493d9a6f2049a9ebc3f50e7a1482056c06700da0ab4048821f015a4f563f2882aa7a712ec2ac8416a7a34f3c74946238c463d249dfc4311e8e10d49df53cf862a4eea9e6c1a3279723ec9e4c8070ff6049a9e3c00f01554eee035806d03f6190c096482190522082321c8271001188e0b38f2b02c23afc2bc86431e8e10ac7a184251e8a45ac2198f4f0c4e3c6c19b93bb0d82185421084110a32188c749811300e601ec043806b00da336c66e864b07ea144428a84530d321c9c24e868503da026401c830704223c5409381e10ff220a411053c5866e0784110480d812220329e1c7e50fe1190e9dd84a30af2058475f8e930226059c795808100ce108466d8cdd27663d3c880842f097612fc25e84b51e863d34710851907a245ac0d1861527820fd42fa86430fe6032c04780911b9202fc43cc6a10d0a0a3c3074643822601ac03687fd101221e40948135068e190a9e0ce9300d6019c233848d1b920244093937901554eee2bc93b71e8e4eec7a1842f277f4ecc7a753bd82524e1409b53bb8af24edc7a3842125864ecc88053b9810213da9dbc421084a10ac7a292c31e854ed61838038a7671b847a8480d81964ed43f844df8842128c66d8cdd084a137c21884331e8a3d247a7805b222a0f4420b86230a52150c2a685451d7e3d342558e210a321c9c406804900d6019c949809d0242066c06f803901fe03ec0f38f211b923c5413f80ad0fce20249db480d99ba336c2128f4508623d2421083d1082e150c2198f4f222a188c28c87270a9a3afc294861f0c4e016c024806b00da0aac04e81210072077c13693b305aa20c48d1880d03364ede47d8e92a76b1f9405553b3884210942198f451e9e445430a8627043e3c6a9d7c09501f603721b3d08921820d9a9d6c6fd0e0a4eae89a939ba1560db29cac25104214e3e3a0832f06664746129820ea32f0be41a28318a2cf042486c50f58fe6202409b4b7583c207ec11085f50c2a1952589c049232d2bf621880f723a11e365ba838515f91c4e1c783831625102e04a80be864343d41904379876a03641db43218d7613b4229878d09ae1a642058685059a13449ca86ed04b610f4190865506f2459c04f871322d6106c24d8037017a09da8b3c7ad07691c4e35d84ed0d321e349ca86ed04b6459a1bcc05b08a64e3c1bc835b0e261cfc3d6926b24d90c8635d84ed08a61e3426b869908161a1426893950dda016c311939b0641240644d8900a5cf16dc97353a3961a))) (q (q (ReplayFast.packedGroup 6 0x27060bc81750071230639f93308ae716dc5e14061809e018470c455da22e15c21afc66f0cea0b62030cc8f1922014471d80531cde27cc31589c1023e01849f38e7880c327242fa855d00a238ec1af8e59191e32440298e6f13e618ac4e0811f0c4e3a0c30a806100be1d8c32388c1114a15cca308142939315740288e3b06be39640298e6f13e6189c74183351c6639ac4e48e78a8b307ac1864e6b80a238ec6478c9100a639bc4f9862b1382047c9f349c180a639bc0288e3b13e6189c741862b0aba324464787110e7a0d7c19a8e591c66272473c80ad1cd6270470350e18d4218324f9c0511c76014c7378c91191e27cc116803303d651642aa90e1028551660298e6f00a238ec4f9822d00664f9c73c90d71c66157439e835f1cb22724741843d0ca927263b189c9062a381a9f3c16127cd27ce0298e6f0116021c4f98e790a9a106c01a814293e7014471d824d1cb2093c741855d0ec627241a289f28abb014c7379459191e32443a0855528b638b42ae8e68a8b3014471d80531cde5164a2e815f02c2438472c8e790c4e1d8c7415459861e002402e945d28c2381ca2c88a0a8bb517c3a080511c76014c7378c91191e5172a30c05d00c205842ba8e788ae7014c737805d00c214a42a685731cf1517e0298e6f087610dc04487410a4613fc282814293830c542fc89c0a8bb050c01a811f0c56106a2aec15d036a051409f811d0aab15542ae8726a8b7014471d945b03d651745ea8e58a8bb0f0c72291131cd1516e125824d1c8a0f0c72c54598ff604a2870c089010e4382a2bc24d045951560f1820ca8a70c24139837ea8a318cc959862ca89f184c12a860ca89b1a7c1f68612a8971a9c153544989ea040c24e544781fa4a92a22c6df0da61a12324c649117e2002a21c4fb0b0d4c7e46a834b263e246aa20c25b02c60d8a9fad3f511ed50fe22b8592a87b071c2f0543b8bde1d749af54398a461244290534f8d2e0e6c9a7535f89fe4d7a948d20f0b2e4a42379d2c90f3d1bc6379866f0de1245e2f38916a86f447c2c254358f06447c9025433882a4d74a1385690c6647c41278033045150c62e687bea85f057c0a2542da5461da2464c8c9120d50ae2b58562a853141c2af5427882a1d742af523d8e9e48f2a12c7cf0f09508e2d59084a76b099c13593b4a84346ac4909134a15f1cf4857541f8f821e52a0ec25105e94aa63b292a90c31506e1838332a83344d4332836ca4730d4c91c54178c961adc37454158d72460a9ced39d2269504e1a982fb11da23e43b3541184aa0852a07c44307e950361a591e1243348641e2540b84c20db2a04c1e30451501e12d8360a1631a9c85853f185be4fc2a02c20b0d420a82a01c8c30ecd47b62d683f323da147c2928449280313fc2bd48c3918623e29ffc16527fb042c0ee53fb860e0cba9fcc2a9054a08041358038a7ef14042d1930ca7eb42243cf53f38e660e2c3c253f183e20a82998c6a126612346468885306814fbe18a81f6a7db050c08fc11f023a1c9a3fbc87f0fed12860b0854d028112660898128892b12843398498890f12542438684a75303dc9d44cdd88460f3c0938cdd07c5464612d9190a7d7185c10f53e58d42183a9f0c0f7103622340ec84e30336128c9d753d181de00f40a8812d0ffe1fa48c9800701550d7e0af824d06bd20ce30b821f080e21fc41953cd807a03cc3e546038c06122c1fa53c181de00f402781130fb94efe33a868309394646014802102ce4642366c6d70d9a1a12273c4430d32139a9ddc6950ca94ede39f861289b321fc40744d389a613629d9c6bf0f7d210e3ec884305d51fb643987eca49f021c2bd514581164e7a83ec0810af53ed67da907ca20304d47a6c01504393d2621e841c9e871b149274f158e161c5c2904e218d8e0ec43de4cdd90e6200a43cc1650af518e6860862390c60f1a2a1c11b23e1144621487da89bf1a940efc73b0f35043e241848f0d0902b628885190e4d01ae033806b0c464efc7a480ad1e42043c08680ff020a3d1c7108dc9084a10ac0488f451e86137c28a8e931e96077c23980ab0fce1f8c3fe91e5024e032c08881130336050475f410f815a3c840878f43085e10ac7a786e51e8d043e0568f210c4601240878f47084a10cc7a28f4f04b2437a087c0ad1e421b94880810f08ce02b479084210092188c02d808d04a23c541258f1b03c2095c79585431b923d3c035806700da3a4c18a93bb025a18e43fc87ff10521fa410f80ab0556023c0488e210a9712fc06f410f815a3c8421080490c46016c04682511e2a092c78d81e104ae3cac1e883f50bea4f42056c0ad1e8a109443c8f46815b016c0568dc90a86011416f93bf1e92108466d8cdd10f23d1c2158f4307a2144428c810f276e44542a585450a9a187c31387271e9a03ec04a80df05aa04848a24f4d9e363afc7a682df1c420b6c0e882ad03462ac2273c60307e9043e9df8f491d2602b46e48543008a188c210810f04b6437c2bd80fb03be3882087c8791e8e02b46e48f2b09464efc7a4842b1e863a4c1e885430c4601ac03684210af614a42a684151d7e044c27383f50bea182478a831502521fe43ff8805104a043c0ff8e2104f2102e07d840a89cf10ac7a18e93022601ac033842108ce0fcc32a824f09ce3c6c4468337101204e243cc0ad1b924ecc2a1c42119b6) (ReplayFast.packedGroup 6 0xfd401880beab6323b442683388c231cf4308557d870655f2a9ec439097610723f6c4432a790f9e079847107ce1fb405855af812a4ebc36480daab5b14bc2538400a673083499c820eab5707840fc42d184e20b4493755a982021304ad3c1c52509569633984d6ab47091cad0c15b0fb521c634d86ec87c7010c43887db001a0f8aacfc0ff2549567633d868309b5566e18a812c8fdf0764a5b8817001e1fbaaccc7e91171565e23384f6ab2b0b3434255938cde19ec150555b820e556a865c2592195564605280a30d09563e39e955c8c3f187c25e8418ab1b0c1401c558b8916182c1fa5589806e083aac3c10d09ed56162609583820213daac0c6bb08a655fe34c8684aafb0beca6a9477063506060c0803888f71a3c227859708f5475e17f834123ae0db2abdc75b243d4bb63be92ecaaf31b1c1d887b8aaef0e441a9924725464a72a06c385281955d6182830722b155ce2d881deaae343c4605c17702e644fa5f9c69908a649445f7c2bb15bf03fc8524adb8872106256acbef15b62b542da8ade97df2fcc5f785bd18152fce2e185b917e541f68f288050196003c09a42db810a41f2169c2db0cf60b4aab7c7970e762e2a4e4c69d139155b60998bacaad7080c0f75569921e231c300556781fa4a12ab2c5070b9a164a379c72b0de542fe13190beaac71adc31655618362164a9e4c1132791557e0a493d4aabb1a54307555b891a02faaacc2790425555e0888126a7bb021c04181dc9067037406d84a3055620ca091c12327b9555623995538122554a857c69f215d554e07380aaaaa306bc86c428f851e1a12aa7c4a72a3d55360f0821caa97010c2159192aa9310ec046546b839651aaaa3c439097e105aaa2c4cb03764ebaaa1c87f00dd55068c9881d903a0762154c4c10202037214fc29f0cea0aa29d0c81903b100ce0168027003e00cc9d044d989b21012310c6210d7a08aaa9fc5330ae154f63048654a9b31014a6c83e4aa77189c1165539887212ec20b553782ce0d82a9ac4490af554ce10690e10421181e3a08606aa5f0594a9755318226052429493caaa5f03f40dd81dcaa5b123427b552b82260524a94c7fd024d549e0db8144aa4b06ac09f552382a2067ca8555218eb6174ca6b551f884a1002a8ec25b0119546e0b280fd03b952860b281dca79305249e494a0aa33039c23884ab1019545e0d881dcaa2b024407380caaa270594085819b03b9544634a86eaaa1f059c875550d8876105aa85c113296d54268a08524aa0f4ebc1d59484a1bf095486f5505888a15eaa81c0530a21540600f8027011953fe0f3830ca9fb0074012808c86530ca41918726a9f70704a7353db8fca4f6aa7cc477015553de222810b09ed53d61e983f4a9e7111425d8545082d53c6446888b0ffa1f949e38128a9df0c8c10854ed84b61952a75c19f28e953a6360862e8137041c24694e500620f4c05f828f0d99026604c809b0d09539e2a49314a9cb18241fa54e3895606840655455849251523eec03f0fb9538601f815508621f72a6fc1c32549537639c8796a9b713fc2b4536f808a040c04644e5885603b4238809126de139225cc4b909861a12a6cc86f10ed535e36287bea9ab0e0c47e54d38e561e12938c5d32689137e2e99270899b1d441a291c72269131e1d184de858f131c266868485770aec1638684a9a307040a254cf8a6604daa66c1070906026c05f51e383b2478c2b846078c0e0cd2a65c1e11062209c0fb82e1043948060aa8127240215c2a64c4c924c1531e20e841f010a00c406f54c58996105a987c165261e21e2a61c23503c207eaa60c25b04a6183aa5fc4cb250952f643d9193000a1002a5dc4f70d32127aa5cc09f0576037aa5bc1d92222049aa5ac43709964b0a865c10d219552ce021842d232552b6a568d54a96314cc66554afa95e348c1e18d3aa95f0efc1e08d1ea95b0efc69f54ab813a44faa53c67f294d523ea478d6a86230c446798d3b062e3272a54c0e9190d529e153949505494286352870d2141529618981530251528e0a494a1822604d2546ca8122a62a32a47c3bf1a9948961df8c9c9a03523c6c2842b1b3533be67792251a014e6618b9398a93f05640a88caaa93b43f4116549b8ffe049aa4cc0fb012a036aa4bc047008a0a9aa4ac5ed0be64e52a49c0f901d6321a188d49319420c4464b549386260c5467b549186660d6a677c241047633baa47c433085e35f28ecc1e123b15226a4487d6a91b03bc07b8c62a9171f6c3eb87e727b71fec9ed54898ff604b2a43c04d18e9521604a80dea907520c69982371a31520e122823b1a0951a621d9468a903202c09b547f994e14cc649547d8112022c1b15203826e480c2b8547b884a1f5aa3cc34b16d93a0e2f685f31d0551de8608844a8eb052c09b547380a6013c66154718e2a1c842f785f10aca158c25d8418a8df034426b4b7b86a62deaa36c5ed0be60954108546b89824ebaa34c5ef0be2151420d5467855a210aa32c48928c710fc1fa546185e2096c375545f9a0232b418a8d4ca8bb35341e18d32a8b7059c046825704a60a8a9f3c10709ed4cc641487caa3e7170456551178b8e2faa741c253042139e63ce91f723e539ae66a8ccf062a32526cecced1aa20f0c69a4cc99b1a36742998cc89c670bb43754c91916a46ac1b449f38f8246224e4c7370f35)) (q (ReplayFast.packedGroup 6 0x5a2e276845325b15a261d082692ae2238c10095c4a223044c0a49110ad0f0ec4b42c5d929ad104e2099450ad074bcc99d568185c256fab3fc3ad252d59f635f862cacf70e0c1a9863929a9476e3e3814923b559be3ad86c72cdd59e62eb87beacef17649d9566f8bae59bab3ac049008e184ab39c75b0abd51e61a99478ace31b1cb37c3b10f7d4cee3a5933aacdb38243d8966b9e5659a6724819d1dbd4d2e132934b23464ebc0f182a2accf115c24e562d8d224b5c170825f2c5a243ab32c5e70d5a114446d56638d7a0eeab30c7fd1119597e0b783baacbb0914aa0565b8696570c1e2863505be1bb2863c3870ede0bfc3ab8659218e1e12b2cd0c12ca94fc69f883c4acaf563439356558cd21c141b65653a3be02aab28c4330fb5593e8d392d6ac9b113446d564b8d6a236ab24c3450635591e02c805b0c6520be34182a2843b0874417880aac8b031c72451dfa3be138ab21c75b28515906097833e86030cec19f830100a24cc410f53878ad61da2905d20b019544469c38134961f44440ec4b0796122c3c9ae8b06ac53179cb14563f90ce0f12b1ec77505fe47843ab90c4ac77118c230958d00720804196563984c60daab1bd1e125e6570ab1ac3a1017a4efc8ba56338bce1ab446d465b8cb60caab18c6ad11b958be1d09342aae700dc1f6944ea4730e0c91c4de38d4655ca237cde508de378ab16c837050d48661c29219281558ae33388eeac531d4c47755eb860a57aab13c6bf0eb218bab12c7b103423f2a7b1c775115e22d447791ab0cd20dba762c7b12c2d22b645689169c573d8c71581a31d8957ae13395eaac4719cc34182a6ac4309b411381eeac3f011c022829eac3b206c0ec561b842e18bab0cc453093900d601a81829587048c0c14aab95860e1455553438e7e4d0a6f4d01908e237a2871c69921c54d663a59358ac2f031c2de8e54ab8f021c04082f4a5bf041405f4f3f8d26236a79ac25705e93bc610082a69c4b3b040d18e249d87387c75e81a31e7d3a5e1e984649c4f389c76181a31ebd39761df8e0d9cba3bc40d08e0c9cbb067c0ce8e5c9c13382479a8ebb03463872704d5c71dd206847054dff9d0a3a5c0d18dfe97730e5c96f4b95834238225b7c08301020d82249c493172a0d145dc449386962dba242c48509261a12b0ac5e70eaa086cad856139fd63eec1e08f2aac23212c47b560f84ae0d82810c3ab2bfd2eee31a81f10c1d2dc65b88b97068a2eea209c05b082600e2807c2d505a61b249424ee5a0423b9429b900e96e30d4c1a58b70a3470b548d182dcac1b00c406e4b6f86a62dbab05c65d0b09513e309944f04195826467861c9213171448452b18b7e1e8a91ed23d09f616dc9588918ac0f1a6c377560584c60bfcb01c21b06720ac4b00c83d10a14a061339280abff09bc88740d181a2134a336c6b505c2097c33655fd83e257daafdc7512112430489a8665224d57e69238907218242243988689257a0dac3808665226957de34487310bf957d64e095f38a1a11842c955f188ae02f4353849eab871d2cae155efa9220cb2af6c03707b25722af5c20103dd19b6228866d0565235e13482a08f2b1a5c46b870b0f2957a61c181f5281651dc91c55e7871e0b8412f925cabcb0e1c1319247234e449aaf1c21b2352492631b9248abc30e1c3c2890721821d4489386652bad577e48386652b715776132869b0d09576e2df87a50f46199433186ff21e5576621e8416a89742b441f9350a72b1a9ca25939505494a562278597252920e641c8912abaf4b2489a5353a7e6469c9a9540b85f60e24a0555d5868e1d2c3b34b75846a2dd284bc771212d532e11f94ca8137111404d51e382b2478aa85c14b2a1552f602994bca63f1d1498f54b782a252da8f6c73d23d92bf60ac8afc915b16f4456526b8efa49aa936c05b24d950863a89420ab7f0e0cadf544d874251321f3c42b07cd568e21a95a28de71d1437955d38ae62f1a9e0c14b27814eb621f84f68cc319849d652c18e7a4b0242fc5bf10bd196e124865aaba30bfca0555c98d7e5722ad6c4272b59566e0a9959aa9c703b4a714621849e1882a67c14f299d4e6611a9398a8c31a6ca3055cf82a2049a406c0e710194fae11d93eaa7df08fc9f7529d8e8e4a723f6c2550fd9180e22386028c3f10f430f558b887e562aab9c3a52ae54f8e12a93e2ab9b0594a82550781f6541aa77c25329dd572e12d9120a9cb110ca72553b849e54ea938c75b24e1529e33894a6a97f0714a5f49178d5a245aa0bc695282d4f4e21c93d2a72f09449cb538d81da4e3286ec0f921b94a2e3a6928aa667171c999461b8e9a186a47dc14911f523d63a688f491e71d6c47948f1849623c246bc6b911ad44963ba9124ab5f03ecad7540984925022a5cc0ff297101860268060a90b03eca4253b38eb24eca97cc73f25f1508e3519422a58710dc96152638872498a88cc1e32231445621b9114a213011c8845421a842449aae4c75928a1425e2f3909722a5571e0ce819f1ca95636183958cab8b05cc8a355c386961d9a91cc72f2471570621a9200a37702f42f68457093e1a140ba817907da46eaadfd21929a94d36176934c896316f425855bd874e1e62addd1ab12261e1aadcd0c106d9513639f820b11c651341358267283600e2adbc5bb0b0556d632b865f2755471612b91c4ab67) (q (ReplayFast.packedGroup 6 0xf7c5f1844f2eba570c31a8435047623042b88c2d114e1e5c345860d0c015d7637c872d0afe30b42d993430e32158aaeac34b0e964cec3b5872d0c6a2304616431d923242a448d88c5109e211c3a582ff068e1cbca0595d506760ce43b484350476053c2b888a711421fecaaf831d217e1832badcc211236213c3ce82ff06ca05c42d183b70f861d2c82a859b116e3ad43fe834b2abe0cea719c69b0d7a38caba8cb6f21b15a7e35d84d48a57168c29552cb918a5d428f6c6b72d3d1cfe39f83f323da149428f81670e4a0cba28ec73d23f20fcc31a92cb0a391f4e35d87d2a407053c901434180a2013c1a05357a6ae161ab26c68f2c991e5e2f2868b0f2d5d661fa85248f2f1dd4359826311b51cee39d8796aeaf1754a1357558e5e5752ba9c44f2131576e46296c2aba3110429243a38d920e8a306c1e12ea5046608c83810c1a4eac5c695db05fe1d2c1c096c3109e04649d5834b067657ec43183c702960f1407a8339046e0b7c3ce87c314ee29cc46282612ba250848d586ab124230cc8d89713033e30b40ec872d10364cecae184350fb5576e1d08b34a4ef49dc85595daae9f0d2c19d572184ca1af417682d4adb346ac490885d0fa213ec2db879f0cc6161a9d5c74b0e561b0a306c72f2e9d0e8e06c82d682330e941d181190e5e5b621d1c38105fe1d2cb61884f02321ca4396872f06960ce410b833b2ba246ac49091b12182218c1e3819f281a0b7c13094210d621aac354869727560e941d1452b8a021174b9043a397122ae45a089b9137a2df45c380d90c9618341f782d704e209b40b5803882330e0417f874b2d86231433084f90e7204641a387690ad616bc290411982320e043a582ff0cc25b0c462884f2eaa0e8c4b589670a555d561c0874b05fe1984b6188c5109e26ec4db852b869657ec99d95c306760ce44318435047614b40a783c5078e03d42ae4119870257448d590c11242218c8d883810e960bfc33096c3118a213c1a5933b2b860f1c19d84350a56052c0cf811924055d4e4188827043e4a740fc5751a2f21da2ba7c3810e960bfc33096c3118a213c42383472baa0c6c3b4833b022610d42969200ae475c8c42d574d882a15a2b64c6b10b761e7a361c2ff2d91193633986790dd50a563ae86c30c5d0a2e14582950d0918c635b8630881b19343ae86b7081a18b285fc6b3217d31fe0638c7e88b302d422c849cae97031c2e38e64a67f031c99f5369868e4da2ba4c26905e95d1eada95d6ae8b11742c9485390a60ceaba1c11d028d5d0634d86eaae271adcb89573f8cf20b5ab9ec2170671586e35f87592c355cee34c9734ae732c348568b72a5c71a8c9715737881e0f72b9ac049008a127a9c0d38112195c8617f85930b665c843d1573383ea3df2a30c2532b265182b98c21b10b2213c19c572f823e051ab04d60911315cb69d795a909395c4e34a9712ae57111c27b571f82e25c7ab94c2632e215c9e22e95dcae4b0994a0256438b9a590ab91c77504c23cfe2268f3eae4342ac1b7571f8eba1054a1385430ad14316127822e8ccf19ac33390c506dd5c7617f8f62ae370bec3a293ab8d66098c9d541df874a077ab8cc0c105b95c5ea1886792ac95c5681a8f3b0342396ab89c64b0dd55c4635a844d11b9592e228964aae1f0624859570d8cf60a92b85c6950c195c2634d82a287db0fb41ee5419a1124304a0c57078d360a92b82c63726b521561c682610d222152b81c5b715b146ee35c91baabe3169caf855bb871656eab80c2fb263a4fcab7fc199012e060ab7ec70d0bda442419647bb8eb655e43dd56fba08241243b18ff4adf32f2c1c38c2cadef1a0c2308463292e00e2b7ac5a9098d5bce39b860eade31d6c39347bb8f7643a48c156ef8d2e1f043c956ed83e20c62843c3530e8a421a192c3250e4d5bae0c78592add31ae43df532f84be0b8499756e78d665ac2b72c6912bc15b8e3639430a60f45b498356e185c25032a15c33b267604bca1554318eb650c2b6fc33b2dbb04bc2b14e3f9e423b4c0ce8e3ea6cf0b849b3483b8bce1abc10d883aadb71a5c3cd56d9874e2beab6bc64b26b95b5606c82d2ada71714604568186a65a02b5ed6bd16e60e445e853a3ad5a4e8ab68d6bd1fe95b3e10d861cad9b1aecb65c4ed0dd919863b88660ad9356d4af056a18eea42a4b5048e98b6e4ba447456c781b24942b62c6b322694e9e9d38c34a3e7171456e5117a22e17148f95117a22e2b62b5fc6b32d7d43963bd86bd21c9421e1c79086ad872164b6146618cc21c2447791ab2d87246ca0c46618cd21982b5bd6b72d86171c2df8bf0ad87308c2de8bfcad83074404e80dead7f1ac45a755bbab7623f2b5ec38707062e32b5dce5f03423d02b5cd6b9171a0e3c59a56b987220e4c57d56b795d22b742dd8acaad6b1af48bf56b38b762f02b58c6910726575aaeec6bd2bb95abe12582f4ac63179c228963097e72fcc92556ad870e5aae1c28b34ad531de4363917e8f771d6c2e687baad4f1de436390e4a387173c8e151838b9a460ab52c39316195a8e8238e5f03463bcab50d65511d95a7e32586ecad3b1d6c2eb8566ad370b845a2569987425a3ab0cc69909da58628bec6b90bb213b48be569796b25a5618183992cfd4c1e1c99306ad27398c77b819d1e955a46276845309355a3e176826522e95a3622885bd21e5) (ReplayFast.packedGroup 6 0x5e567ed85f91ef1559e0d6956691eb18dc47a5793870e575a954c63725515e4611f95f6977f0e1c5df5331a662088abc7c18d092d1e9612f835c8a371e943d186650a355e362e89670af17098cb2557898b7230427b1cf630b0d5e1e042808903b92dd6418882716e9564e34d95930ddd4d563b886b1089a236c42d891d26aa0db2b04d6090a7d5e161c38bcea58f4b1c29f5783a386307abc0c5b9241d5dfe344943488231044a28577d8ea21b0a983d30725ad45861c39160aef70e1cb1c91a729a55de635e90e2a8671b04a1946d98db21a12bbbc6992d695dd6ae391aeaee702240a057718876106a2c9c45d0b9e164aaf8c3eb2be1477634d91dc95875644561508ba1164dcabb5d3792abd5d9639e8bbaaec70fc428f551d888e5472bafce81033a3c3abaec3530e5e1d9ab92c69721471f0485156ed8b6a49e2b40c7450f3d597e39e860ea54f1a5422983f309da4a9ab1bc697214558c60f6830ca76b092c0f482b70451476644384b2a20308d48ec4809901220b4880535981220322995c05123252b7e07f8adf0d76038297ec4410092015407f91c497771cbc42388c5232e2eecbaa52cb88a613b424b51798d4e09a41ce88e3017a0fcc10195c5093d30963a08332982f597c9b14b2d8b7249e2592c39914bf1d0497e4a5189da1aec8c64a4dac62241a23dc42d086211ea4e7c3f30a3d25ee0dc82d68007480c001855c908316548bc43418a3e140c1fa433d87424be4bb0934307de4ed2175c33d0e561dfc1b282eb076a046417f874b06960e1cb278a4f2ece213443288f906820cec19c83c7078a570c0a580f5046e10d432c89cf06b621044bd8af50fb25794b578644939f1f0c7ff4841870e0e84756465982261f7219ec2eb02320bfc3a5834b067a1cbc396865910825dbc4e74659ae9a2e649958c3e867b0d2c175811905fe0cf432c88412ede273cb9295e923c258dcb4088590c6a5bb45b249cf82322d0cb708afe908304645b496e1167d196608c82eb06960cf43a5974d0d362da492096af10b2430462188c510c61adcae183c50c6a0b7c3e186ea867b04641c283832ed62cfcbb78afe85d74b2c39582ab02320bfc1b2874b06960e1cbb3964f149a293c426886511f20cec19c83c52b86085c11b8435067a0f1c0a580f505d6210c420800312f6273c40497210cb20edc296819b026d293e1c397648cb30e1c39582ff0eea1d2c32c8785121a241cb2c9358949b1cacb2783872ece15ac155811927ee5d745268a4f218e13ec5968a5f14c25d8c6124a4f949e29445929763182d2936395964f070e5d9c1a5811905fe1dd43a585e5248e2434489884f118a23bc434834106760ce4ae183c7078a052c2968237086a03d45268842aebb1cac1c397670ad60bfc27f930d0b2a14aab27d64f23c1501613282ed07425012965c1192ee24b2c3978b8ead43113c46d52cbaeba5d7c35e85af2e9a5a8427c92cb2e495a8639c96db07021a5c3c9834b02320bfc3a596a1109a219447c83392cb6085c3708c152ee6179cb9292cb186a1c5c90e5773823258f459b5771823230ecbb7c3a506f15db627d90c6addb44cc42396ecaed70464ba68c3aaed316bc4e457678e564cec47c9765a1521f3c893865f0f095d8e1329760a8c30bc4a3057058d1a5c12b7ec7232df958c63b99630ad6b1df4b5a55738d3e55ca871c77b21c547b634a91ecad231a64b48535b8d1a4d6a3cac7c10f2953be0f394ee8f5f1df43d7519d8e224672419c23b10655d76bae975eaec31a841d092f904160a9c9a183ef01665632bafc11918755d76bae85af09fe4b2e1a587390e964b2abaec1192eb72cdcba6c5af0d4b0e9c3529084ae63192c8fc572582322cda965d1e125962162b68c68d0c6e4d6c461929cad8705443ee56af85fe5cc4920567d8466087a9a5c2ed2695575622284f6a65723041d086350c96310c99595d516d156f635295bc915f1d64b3e4669915e22d447791ab0cd20db2b56c4ed09a159d612a832aa77b0af4b5752bb8d3a59d294cc07d008e01ec1b0832a93a7036486148c9a5ca232492445478ef21d6c39385690a8e058408f813e867b1d2c028804f13a60d1c19e525382264ef28d8c26306d914ae1c392bb0f0d0e8e3ae974c863b10d49014119863a04641bcc7392da10c7694c874b063a14ac1a583a3236244d435896c502321e7417f83650f86494c92d819b2d5a5b0cafd9039109e218c1bc833b078e0f1472f80f5019e1fcc3fe955f1d615be621a855c8a571d2c18e91350d62199494c852a87474a643a5831d226a1ac435486652d8a454c8d8852b24b6494c2d98c210b6e29e453a8b611866304c13282ed01b213fc3ae84150746136c2b48227027a4562295c52b17f557561769724863b0c7408c95d52da316bcb6d55d58e720c729d5c38306310c7618e9299870e4eaa306c26704510c76bad891b063a183448c90a923c2304c2db84fb2292231408c8a7914ea2cd4aea856b2da21cb4616944d26862f8c392844f25324c32b68c8c50e960bfc3ba83652b8623bc33086350bca2304b7c535787a20fd2870d0a922924d5a306c1190f3a0d6c1a5860c8f2f1cf4870460d8f865b4218ec5292eb62464854914912362314427891d118e04643a582ff09fe0c741a591e106760ce40978b8d0e822cd4aea856b029e4c3499293910b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x113c63f87d106922f3c2c286f90e0e4af2969c4fb25a54e6eb378b5f24822eaa969c349179e4b4c5d551d587424754b478b5ea3ab1d041d092e3186e29bc538944d18560d245e78263070e47541b552c98c0222ec4869246a14f17bc2f686549f975eb42e38fc78b8a2fe48598c109d3b0d245e78e9d0cbe195c61c838728422eaa74ec349179e0e1c61c8349179e3a7433286ab2f521ac46188bf917560bfc3a891270cc246ac3988913124230ac85396d7182216dc2e28c1f1f7305c45724f918e62578274ecc3906922f3c3d08e9d120e30e41a48bcf2bf62eaa74ec349179e0984599826316be4fcc74e4f1f84c23b461c687a18f423b4437d939a9da344d437a87a09cbb5d345994c7f9cba30dcba68c7e9cbb21741a48bcf070e39748938baa9cbb0d245e7826316be0e1c63f89111cba3a765c59405248e30aa72ec349179e197c48893f29c7b1a2c39885970f1531fe42e8b3306922f3c4e4d1e1175519b62ca8349179e0bfc19d853b068a15ac9868b8a8cc7490410d922705610f4e12a820e87371ccc9834349869205ec60f434987a60e7c61b839917161ccc1c0839b16661a443318c39069205bc57289c9252a2f841bb8a6f14e205cc0bb913f0ee61df435c958117f238f49498b5f18fe19b271eca6f14e244fc3be958117160e6c5998795234600e40f18bab06b642bc1a29733185527269f8875b2f111e5622a977687a70d245378a7102e605dc89f866318720e6ca2980390f2a30dc4e495ff07a6512a4e4c39b16660d243318c390f2a30dc34889c91aa605bc57281730ee62d7c170866d1f862fe4ae3959f2a4246bc0a0891f9cb63cec0ce8eee87a71a54a2996b5252e0f4c388944e8cb71d04199832f04a64c021a4c39b1666198c61c83ad16be0b845d5837b06ea05bc572817313925c9461b891f031206141a490d903ba0574ae38f911f72196c6eac34517150d2634882e10ee603945b78109021634847dc8fc91baa3a747e3866d068a0d242cb94f109c1247e5998b5f05c22b9448f8e3d254a567c0408b6f24d204fc3d88ed1033e3f2a71ece5d253e04fcae392692c4a38f272ece5d1c3e2dbc79a8ed1033a38f272ece5d0f623af6779819d1cbd387e723819d1db9247e5998b5f05c22eac5728f1f2b8e567c09f891e93930e6c599838f07262e2c61b87c1269d247e70f8ec31d7a031c0998bf90ba63042331c6630b7e56da41dc25f05c220ea331c39b1666247c61b89c90b2a198cbcf49c9923e5ec41cd8b33186e05cc0bb89c906f655cc5c597b507264b22bdac74114e229bc3988c2b0666081401c91412a114b261cd8b33186e1a44964557387362ccc61b8691072a55cabd8c39b166630dc348838107322e2cab9c73325934b24bd649c987362ccc48f8c370d2205dc0b98a7114de514c01c89c90e220c0c5c5944b072a1cccab9929517c127265388a6f02e605dca29803913924504bd7c73d2a130fbc29249c9923e272461b544b9856514c1cd8b331716084c1ca81f51f01272694b8b5f28a60e6c599944b271e2e2a48fd7af108a0e6c599839f123e5ec44e48c2b2a122e2c39a838f2f67465c5d55509873e5422bd8c9c9185607d45c595098e825b6a48fd5090fa2247cbd657afa1125eb646a8baa8cc722ac84485830b02198c37f879eaf3f241c472512b8d5a44aaadbc16f15c9426e27d85b70e9e426a42fc4512b6d0e6ebd6839d17561dfc42f8c2b0d420e6c5c5826906b60e441a297af1fd60eb4bcf87590c961a8490e94092cbd5e7e5af8bab1862086cbcf8f9690bf0e7442f57af986e1f0c1c88ff4aec3211c8cb53f18b6616f4a6b8bf890bf09a45d5839b17160d1439a974d186e0e4434d9247121a244c423886927e2465a39fc09700710e6e1cb87410d360e6c39f8be102f6307c42f85950b2e1e6c61b485f87361cfc0bd8c1f10be2f8422785831162231c1cd8a6f0d3629c41818269072e1cfcab88be10e825d345929761186e0ccc615868f0e6207c410082070c02450c1b083df02ce148a42fcbb910be30e41d78ae506060e6c538869b14de05ec60f877d2f121d6c9af867d2ae148c6974858290bf0e6c538869b072e29bc39f817b183e0c0c3a082690efa05bc0bb81732ae22b9489f85bf10be2fe43e98201216d217e5f08c1f089e1d0425186b108ca3a5c1ed87270e861e7c48c91492462160a1cdc6b90d6e30e4618817b02de0e6c60f473f8d3629c4537968887371aac3a68ae50b7e1d0442f879f179e24648a4873f07365b6ca84c5950b06113c2d58be08e7f24643e7891d118e0c0c2df874114e229bc61b913717c216b41cc83330e7e07c46158177248e1a2439883930c022ccc1ef82012a11217e355874d10be0e141c38b332f5b5d3461b57ab84c20e141b657a98e0e1be43328657230346041b657a78e0e1bfc37c83872bbf56d4ba395df0f095e964838784a8df1d04023833089df13bca3757a3a34e46c202ec7fd0f92017409456ad88a65ab2bd0c6b9076650c2bcfd0fd045d5e7672c8eed033a3ce2bcdc051220120463ba8810a31b1ae48c65767870e5d9a897c6a7225d5e661c688e723ab469c92348118b7a1144bc5885b116247520d3c451034e20448a490a923ab161c38391d4a5531d241ff86ad2551514635b9450a69b1a6c9a657298eea5ca2bcbc1e504ed561e37495870dd5) (ReplayFast.packedGroup 6 0x10d46bf4a998bde17cca2b49fd95325e244fe87c2af132a649cf86710cee1bac14886e9021a095c8a285ed2d4e059cbc191ca95332a64b5356af93a20e4c1c396aeaf0b346c30b8d929533059c391870d06b60d84129833293fb1e44adb49a593fa2a6410d89a4af0736a46c385f91a055cd60dc90d8a73f17bc12d85ed273e1952b8fc4492e3d4e6e12d939aae3f096485353a78bda17bc9d357198bda17cca5556f798be11cc6be56f386a656fab6dd0a10e4617b42f983a5271d5a062f685ef04b65a02b6cd43907e95abe33b867d0ce22ddc4ea957115fd5a9e390870d0a455a3662e8d5b08e23582b40c4430ca959662ca8198a3ff47fc61d565798a2334c13f8cceaaef1d1cabb422b849e08aab12c67f0ce2062c1515601ac020efc6a68d518dc63542b05c7230e1a0cc41d456019ad61b8c6b755e19a3e33cc13f8c58a147114485155bd891a0fd2adbc7210e1a149291dc5ef0be2153420d4c3fa476491a59fcc3f03ea2cfa8ffd1ff1845569607d808cab33064c24b4d359a0634d413f8c6aaae706d40ee556f9a06354418a8caeaa93093c46f54f18e461c3419854d1a95e336466a83bd19a50a462f685f3052252ae128820ea8b31c84386944d88821482a25c15101de1f6c8c987e70ffe02a4a1fc00f2b9d501625180e0a7e3046ca55539b888e429a5cbcb97172218dc5c953818cea19ec37551c9888a4722999c69129a54b9e33795a4a57f13fc8b152ada7021e2a944c3870f1148de27d92e6a44f39d42569064a0e741cc83584a91d01482e283943ea3af2eec48d51d58eb6141c7dc489b88ba226a8ddc07300ee15ec8ccc75b09fe3ee28a7c6bb00b601542299198a2571d1c8a751258d625a0235fc6bf0eb2591a86fc6bb0ce612dc37447a58d221e9284bc04721bd3f2e05595990b31245612f89149f8f1d449164fb980ae016c2b44f3fa512032a74ec2bb2149397629785331e1d31fe048920a98730f0481c4c3780b65522618c6830cea5cd2615d1a12c020ad260fc1bf0a853046283971e97f3085cb8c4be182be53423ead4d50faa579a468c5ad03311876468861c8cc71abc3314bcf871a09845d5c6b30f412d7e3a796d896671aac1308693212d2b961ad8ffe94e3165c93e48e78a02168c2c9489b8d8a136a30dd153225a186a3d3c64b2de519b621c841a8c031bec3c245a78266475a1a4c753225502d605a8c1f0ef629c45378601186e3a7433685a706921a1c3448691185646ec5994349816a307c3368601186e0d245e787a716664b04bcc8c2a8f4f29bc53880b5183e19b40bc8175227e180461b8e9d06922f3c8ea96a717164d4c5af466d8c0230dc1a48bcf17c21a3c3368b8b07161ccc17d92bc8cdb180461b8be10d1e3a7405a8c1f06922f3c3ba8a7114de1d040bc8bab05fe19b495e93170dee1cc442d8c2b0b46140419e85930a4a2ccc5fc83ef04c23cfcac686ad21b630c2336c6010f4e30da231c7410ef619f423196568c0302d460f85a90c022e2c34b81de8c03397405a8c1f0b5218041a48bcf281646ac490866d0f8230e2336c0b5183e3f2c7dc4601816a307c1a48bcf0cda30dc2d495bd255a2ccc615868d11361cd4a0581f510b6231c30083df0e7248da44dc0b5183e19b461b85a917160e94ab747a786925e12336c0b5183e168c3368b5f244e2b945d58349179e098c05a8c1f18fe204c892885b235620f449087a718724fc45fc80c70d6a0ad410d8c3125b616cc2e681a9026630423d3c0b5183e1acc9998fc70f4d19b674e8349179e489c57292bf1666239c8d5891310b2213c05a8c1f0d8e2eac8c18c1102664fc45fc85c327360d245e787570d220e3463f889b2c9e1e2437c866ca7371c5c2c687b6a57f4afc9cd8b8aa7e3164c38b9782a57f489c57280b5183e0d245e782fb07163a741b487bb10b22eac608884f257d4e6e5378a71016a307c0ba8179227e1decaee83a10e8219cc23096f72c7656341009490a57f04cc3ab83450675489e05a8171183d1cee1d2873a85131d54b5740b586922f3c1448c39244e304405a8c370eee4afc2d985bb17f21ce4ba685af09fe2cccb6d83a51716502c8d5892125a6454c61852d38bde1d7420a86c107461c9c319811f28b1117e22f80d509b54afe1a48bcf051230e405a8c370e725d342d796db16660e945c5940b23562484bd65227816a30dc72e8349179e0a2461c85b7016a30dcbd689192152502cbb78b8a851302d461b86970511428e2de85828567098c1599227211d1e1e39c96ee851302d48518c36816b29c453793f117c21e1c2ca82890e521ccc3988b8b18561a7c1f990af0a4a08142829141228e02d424f428985122eaa8a5c7750f0a243c48396592f1527262f286892296491a144c7870b2a0a245728e9d27e22f841a48bcf2eda3044b3784ff16be579461588e58e7a4afa3c3c28915ca3a749f88be106922f3c1c388e50f0e4b4c4838c1121824e6a472c349179e1ccc3988b8b185642c459988e5120e43044e4428986922f3c1c38c7f0fa20a2486891ab12261e1c3c486f92c150a261a48bcf27e22f841c38289166647545c582fb0e664ddc95e88590d12211c61590af03e25eca144c59506922f3c9f88be1070e098434892f52f32216c8d58c2b106e244c857878503e21be4144968d014e58645fc53f186922f3c1c385970d1e)) (q (ReplayFast.packedGroup 6 0x356c67c871b84f24e621fec42107f9006654c8018818706242924019900e00fc68880511a7e33040a48b65152e1f5c00c8bb31af9006600c8d111a7e33040a48b65007e01444038a970fae039408980c30e36317c07880ef172d030e15580e5100e21dc2228439088e35fc6bd8d85299e14cc30b819b0186101ca028c828033344469f8cc102922d9401f8051100e2a5c3eb80e5176600646be4bb381f203dc5cbcd2719be073e12b93008033073c62f88071a7e2a5c6608d11105621dc38d84450872111c6bf8d7b1b0a14cc9f586170032101238dcd111a7e33040a48b65007e01444038a970fae044c38a87230e3617bc3868b971afe51c49368d7b299e35cc6218d2701ea061466f4b979a2234fc660814916ca00fc0288807152e1f5c0b38b970a5215ea5cbc16711f6066c6b98c432486349a54bccc10bde17c421083fd273636142148d7b0832106c25d84bf0a52360c64181a311f5073e6888d3f198205245b28051007e1c54391871b0bde1c345cb81cf0112059c0b18d7f19be03bc3eb83fd084e51c454b4b978fe2021407287d707fa04040858c8319be06749ac43fd8bda17bc6a841cf9a2234fc660814916ca044c028803f1766349c6b98d55190603c43eb8421100e1c54391871b0bde1c345cb81370a5234349368d831af6073c21283fd07f235f42608ace972f066c5cb8d83033e43f26aac0f10fe24d640d18b971b052ece69f8cc10fe2355464180e717664d626aacbb51ae534fe6aa8d3f1a4d35566b9815f1a22014401f86770cfe17bc2f882df046e355416b81c9249a428404280d301fa040420c8cdf1afa35ec0a8947aa143057c6b9867f0cee0b7c6aa82d703924934688823700a200fc2f685ef273e337c0a890a0a73f057c6b9867f0cee0b7c6aa82d703920772926c0e5248703d487ec1dd19bd35566b98d5501ca03c407a80eb18be337c6418095036a036a6aacd11046e35cc6888051007e17b42f78d5521431f5c2108b9329da36126aac15102aa337c6bf81b50a853546a768d009a7f095c5ea4b65846e08ec6938b651b092e5e0cd8b9703ba320c0ce8cde972f066c0ee8cdf01ea1f5cad48d7d297e2e5a686c5290bde17c429885371afe5dc46bd4c439766320c61ec0ff176b0b0ca6f4bb3833606748b38cde96e3014411d87d6969704245a5833719822dc46b94b4b97662d946c287631afe05945a591af03362ed4660911119492ed60da8d7297672d946c285ed0bde2ed44d28bb297af00440544b97884a35ea5c9c4212f1210a45c8d23b1af52dde0848b7182ba55ca092c11302492d2e1879495169633e25b2c6e31b0d2d2e18a8ca496871c8c3868291065e525259fc67d0ce256642054b3b8dce361a58ad71915ff09e40544a97a4da35ea4fec16d227d269631b80b48bef015402c82dc85ab0b545d743b58bde17cc125822c85ab17dc1da82d5068a2cea16ac5ed134a17dc57f82d5076a2a5c176829105be0e044fe83c519e6219459d8c2f0f9e491c59f4a9785be0e045b28b69187e0d141cc8b42876b17dc16a8aff134a17b41da829113fa53c21dac2df07020ea41768b6516d22d0c1a28c3e85ab2bfc2fb86770cfe0ed416a8b15152e0edc5a581c305ad2d2e4fe85ef21ae5894b0542d585aa2a5e54b85f716770e645c742d5876a2a5c16a85ed0bde2e5a16ac9fd0e461c34198867f0cee17bc86b82d705aa070c1db4a97952e2bfc3e186770ce21baa54bc3b50c6a2c5454b83750bed2c5633b867f05aa25ec6bc4af58b5a13da54bc30f15fe17dc1d4834513fa3534a369624876b26942fb83b5162a0e6457a85ed16ca27f42f98213152e2d0a58ac3b5073a17da1dac9a515fe2da42f68b650e6217dc4fe83b5169634fc1a28b432c9e0e8457a4aff8bee0e9457f90a1166d2bfe5b885f715fe27f49d38d4c95ff17b42f990a1042627f457f818b2bc12bfe4fe8d5092f717bc2f9824f045917de4fe8b151a7635542fb8aff0e1a42844fe86770cfe1c8c1db83b516e20cb4b7e971912f6534257fcb1513fa34ec5c98b3b068a2bfa2fbc9fd1a762e4c2fb8b772486302a5bbc9fd167634ec5c98aff93a2302a2fbc5f7197e06fc1db45f797ae27f469d867f0e4617b433885ef0be61c3419b8d0d045a435c12790fd065a33dc6b58aff17222e645bb85f72c9d2f5e4fe83451a752e4e02b80592c092c564fe85ed17262c54926831113a92c565c98bd721422c544e88aff070a302c5bb4b15871e0e0c4be8c0b16292f5e61e8aa317320e0c6058bd6987b0e44b574b9393fa2cee391870d065d26962f785f3055608c44d283b51a1e086c9cf8b931aaa0e1c1c28c4321422cea5c9c5ef0be60aac11889a5076a343c10d89fd1a7e0d145c98c3d074a310a61ec5ef0be60aac11889a5076a343c2f6821b187a57949cf4a97868a07d467949a58bde17cc155823113fa26946838d0f07760dd40d78d0d077e33424d2c2ab0bde269410d8a971815581665f83371a194e7e5e6821b1695378e3aa86af2c0927f69cf89fd0112022cb6d835893fb0d6c4fe939f0bda17c46f183f4af675ea46c4579faf3e33829cfd39f0f864e9c6d457b18e425eb63868520a7634ec421a84331b2d4ec69d88d9ea8cb17b42f89464af53366c30b8d14af3f334430b8ceaaf0b5e146d45799a7220fd2ab4c6890e6255a49725789885e) (q (ReplayFast.packedGroup 6 0x119c066819b101a2ecc59d86e118d503363fe85ed0cfe19c42f987e3019a003c0488bb31676061c62682a5273604ac1e98310819b1cfc2f685f108860fd423385ef019a1fc43f280ab1766042c0ee80870ca92ece0c28c628fc71b946418bb28e7f17b42f8844307ea0aacaa4873f1a2a0ab46958259190619f4338849d02064b6417a473f8556552459d86e50e7e00f462a82ad18ad1cfe3f1810b055655240268d05177e341c121873f2942345a5dfc10b21b11f8e085804d055a1b943f190d91a3d1f8e11c873f294234b239fc4272b4104562f685f119c610fc59d83f518a2119c01e809101ce02ac40687e70fc6066c8f280cd05560454aa48cd1055a1b9466941158ffa21ac0268ceb08523254aaf8cb1022a33540a982470fb5045654c8ceb08520fdcbcf84070a5250ba00bcbbf002a1cfc67384dd0cfa0fdc33b80c109aa320c2f685ef0be617c42d683f50116005c08a8bfe802f17b42f8801509ba19f41fb86770182135439f8bbf19ce16b41fa808b192a16bc28a8c8319d6339462380ed009a17bc2f98017180a0456116979e802f055401f84250e624b94ab4890d048253840378017022e045443f84032c52547a641c5ed0be2110c62fc5ad07e92efe00a84dd0f3706140c4879a8e7f0fdc26e8425002a165439f8bb3830a1e6a51ac7210bda17c43868bb28f3719f42f686710be21274a2c83f48e7f1cfc0768c51012211ccb29473f8b2a19f433b80c109ba135402486710be617c4386897b031632c43cd8a3514721cfc4e0816b15a6068c6748cdb188633b251ac97b1962325433e86770182137426a80ed0be617c451a89c1177e165caaf966109c528d633e8677018213542f685ef00ee01d402c8a350caa5e7a5dfc18b19b228bc6058bbe98871ec42f04bb3a89a0fd25c9c6890e6245525a5c33713c12cee2f685f1087e56f216ac2d50e2a1c842f791150ad239e254bccc9152e14bc2988cc2952f362c29b8cc692f7015c08d873e8cdb1c842f685f10e1a110cb6c43fda78602a200ac01519490a6e38a8721052f015c02d856483ef174c3e141918296076200cc5ef0be219b200ac01500323504121823f1a4e2d0c67c4015832235f400c8d4102a600546608113052e317c14d81290ffe07dc4128a96853700646a085ed0be60c3c18a831319f2356c14d8212852f00546608113032235f400c8d4102a619dc33880f303ee04a4187831519f22d0ca3686ec83ef044c0278d7d003235040a9803f0bde17c43fc87ff100a464c2108d01084a35ec20d852902720cdc4bd8d10802b06446be80191a82054c01f8057052e0ff43ff8b4b1676320c02687d70fca208c5c98cf9062a04a4088801503ee1cfc62f955305065bdc5d98d5a8e7f17cc2f880450e7d2e4e0c88d7d169600fc14b80191a82054c59d8c83009a1f5c3f283fd0ffe015c39185f30be21c340238b93061e0cbc09481110072025c62f8d0d2aa52e4e00c8b431a4e01346a08153007e17b42f983350426344413c94669677015c59d8cf9008e4fc259dc3fd0ffe2cec69381911afa2d2c14b8057003235040a9803f062a04a4004801527e21f5c022882318be09fc0fb4b3b80ae00646a08153168633e418a812902222cec9f84b4b8032350407280f901da03cc07b8d271906317c66f8b4b012a06cc68882bf01b50ff60c88d7d104a0ff454bc0f901da2a5c6938c831a222e4612588df857e237a1fec1911afa0a5c00c8d4102a600fc8c980531af60ff421d843d1afe361438dc76301690ff601f81911afa0a5c00c8d4102a6464c0298d7b001217bc2f8841b247614a49008d7e852f10842188425172235fa0c8c1910186337a0c8c0191a820f0c6c386e71a4d00666c387210e1a148c0618cdf02a200fc38d8d2701ea06443708d85048a0ff46218cc1172601bc43f815f00321f9414b87fb0e421c34222923b0af635ec29285ad0a52049c27b801709461002621c019172f1fecaaf4b65848a540a14bc1070202317c6418297167f024405440c38e421c340614b3b80f606f409f471b967606421fec051153234420c8c1911a4e2a64688803f00a200644118a97046e1c6c66f81511ae60ff41568c8300aa0aac3fd85f30be2537c04e807900720444ae743fd87fa210c1e082971ab6062c62f4b1588e602c238dc1911a4e00644118a991a222a5c3f287210e1a1c6c62f81930a491c6e053829701625bdc0c48d80852f17b42f9827904fe474467c41918032208c54c8d11152e1f940c88c83052e317c048871b19be02a413c9719167e33e238dc19119060a5c62f80910032208c54c8d11152e01441fe87e5007e054458a8cf9046a1f6c40d81d91ae6066c62192a119810a5e0c585f30bda4e5c67c8a991a2200644118d5b273209e404b867d0ce25e3c96f41918032208c54c8d11152e1fec02a8b6519f2064466f81510e36011404a913f02220a5c6ad831702510a5e33e8671052e065c24b840a8e372a64688801910462a5c5b28cf90322337c3f28c5f0e36356c5cb827926923436b7b8bb3831e36025cbc257272635ca5b2c05504ae00642f685f3008e3a0c1079397061e09e462f93db02924fc466041918032208c54c8d1119f2064462f8b3f830e356c38dc283273106460c88b3f0e36356a54bcd7d0bda17cc07c80ed01e603dc6938c8318be337c0c89397167e) (ReplayFast.packedGroup 6 0x157465685290356573c0af8111028120066c78053002e0054bd894651b3603dc0ac93b1195a00fc4bd4291802a5ec4a3293b1002e17b42f888010522318c6388d9f1b3631a407b8491195a0fd401f84371b1e014c4bdc55d12f606aa638c0152f620a446318017100251949d885ed0be231c46a38d4518b2327407b8491007e0fd421b8d4300a61574299897b197531c6bd8829118c61c6c632c18d18c90a4633f85ed0ce217bc2f9823318e2091412382410476347c6798d07041e0a44a4e4c71846617bc2f98d4d047208b468c4c63802e03bc01e8801002a5ec4a3293b10bde17cc6318d4d016a32b4a2e83531af204b447887ff26563462631c0152f6251946388d47002e03bc01e88012762012433b867d18be350c0299503103607640cd855d0a5214bc2998d4b1976015c9f8858918c531c6638871b195531c600b8801002a5ec4a3293b118be1c6c6388d8a98bf17b42f8843718bd31c6123801701de00f42f685f300a6540c3eb87e70ff6573c096959b001e0c3c67f95590151318e26a85dc988f096c589492b809617b449586370c7a24a4037492b809617b42f78a81125619040374c058862138c8e9857098070f0c62c4c0181ea03bc62b4bb3953233ba4d2c19b033a4a8466548df80a60144689480182b2055c6a347e381ee52a23cdc5ef0be61f5c67794ad11e252ba39fcc6d194e32a425493a88cdb00fc0208c968357367ca588d8e825334ac1e18d44815f332c2148cc2802f04a40578017002a062439f866d009206ac02d81148e7f1c84386873e835706ac3f1866d8bda17c40428c008253005400b80af02522ecc22185f10bda0fd428a8165134a07740d78c80825302bc07e812902ca19660d681dc82532ecc00a40af8f36005c00a8c71015e1b8cb408c05002a005c63880af0886429c66a8cd30486338c07c8c9502a600fc2f885ed08860fd402a80490cfa19c42f9824f04aa33446678e6b00a219646728515093a025401c811102521ffc4009193299643ec19b923b196119660288cd301f2325401f856b086219b46019100815f237c32c80af172217bc5ff979f28ca1c84391870d0a424bf47358331171102be21f8b3b28ca237c66787210e1a595c05785208cb3196407f8bb519b5237e67586770ce2311c46f8b430dd9237e6758c4719c617b42f982531d06083c1878327192a318c6728155194a063401f8279086619fc3388c51054a03cc9ed8b7111be3342652c67d25b228d2631c055009219f42f686710be2110428a816707ea569424e4c4780aa0124390843f28ca040462382531d0602340b3930c988f17bc5ff8ce108522cec628803d0bda17cc66a8c4704f25c64109910919a60c3c66880f1192a054c09687fb16e1311e66a82470bde2ffc670842900a617b42f8843f07ea119c59d8c51192a2d0c0a98cd301e244723cdc0170f3633b2057cc950bda17c41fa846718a2012462387ff0fd2209405880af01e2004466993ef25fa3352623cc9500aa557c9f88cb0980b2cec21f86e51806314466980f10bda17c41fa84672736325466a815301621f9c3fe812d061e51b47354c038bda17cc13c83d32cad30061fa89a58cfa19c4a24479b802a1e6c4d2810b02ca57340ee8c8f0e2a1c842f781bb036615a45ffc4bf22291e6e00a879b1767110c5d9479b8f362dfa5d9c7210bda17c4386979896ff19c433b86e88f37005439094652f5906ae2f7805500b232146468c750c2e29b2067c7150e4207740dd81b30ad1005e00a8017019e00540d5879a934b19c42f685f108820fd433e8515030a12720d5c0150e4251943868521035610fc25181650bde445438a89a50b6627f62b4857a934b1c84a32870d0a42042c0b281dd035e06c46bb480d8292494a3f1c049022b04540ee41ab821605940d581dc85ab128cb5b40cf8bde128c88a8ce1095212b46718ce90bda17c421f83f508ce2cec62895530fce1ff4a3287210e1a3254290955f29f632c200bc0150e4217b42f785f10e1a005c0678ce1222a10dc1fa846705aa2cec25d8c5119d220340d18cb124764e4216ac5ed0be210dc1fa85ef22d6445406086770cfa1c8438684d728d21564658943908ce3144aa987e72a563252067c0150bda17c4067843f16760fd423382d518c220340cd810b0fc6330c0ae81dc8fc7554c3f387fd2abe329a16ac10b28ca012402d8bff022b05ac4fe40cf8f360052066c7e90151005e00a8017022a03340678d9b08520fdc16a8d748cb319dc33886ec85ab32a433e86770182135439185ef0be61c3416a88f12f6619646a28b4319fa0cc418a8b7e8cb30424aa842d59b3601340608d2b2926091416a86591b2e055409587dd198a04440da929e8cb3058c33e85ed0ce217c422085150cb10b566cd82450cfa17b433885f105aa110428a81650cb30fd424e812b020655cc66242d59a8a366c2f685ef1b2e1d8c60189a51801033e39085ed0be21c3421f946502160fd423380cf101a066c3f1412b82921962067c0c1167651941fb87150cee19f439080cf2ac206ac0d881af09b6319c3df82d4819f51940858bfe819b033407380eb17662cec3728c56819b17b42f8844307ea119c06687e70fe6554c5d9946502162cec3728c570256033c0cd8bff8e421c343f1c1dd0e7f0594290412b85560ab4aa48c54819b17b42f8844307ea)))) (q (q (ReplayFast.packedGroup 6 0x2bcb4080c0815f005400285ef015e145488a8069146a19dc33896ca815f005400b8ca7015e01a464d86710cee0f0c64e96810dd902be00b8069193602bc656939b01830f0c64e40af80d2326c33b867f0bde030464e8a99015e3264080861705ae31b41568b5c818301a464d83c3002d02be2148069002a001464d82451676313400b851500a603d451a84670092059c0578c6d00aa47241298c9704fe44740a593f1192502be00a80050882059c02490eb1932185c626851500d2326c51a84670cee19fc2f780c12aa60ab416b87e7133220b404693eb04a6078464b4069802a001428a8a350882012433e867100d2127408686e5015e32b41998ca70a22091c11d8c9d2a1e3262288c017015e00540028511193a055c0348c4d01de00f43388515146a19f424e86e5195a043423395030fce554c6518bb518d9144600b8069002a00140578c4d01de00f422086710a2a28d433e849d0dca32b4086846700924bf48e28c6d00ae012c02d95531926329c3f3814b0a2102be00a80050ce2145451a867d00d2127437280170e4617bc38680af01de03a46348c4b17fe2e4497e8c6118aa2d0c1988c590c2e314c18a8b88815f005c0a88015000a11043388515146a19f4034849d0dca043402480af0fce1ff4096955f061e525439f945f1996015c8e2473f802a001405787e70ffa0ccc00b8151025a0c3ca4a8515146a00fc338867d00d212743738d931a060904a814333802a00143388515146a19f4034849d028317bc0a040af8ce200540028515146a19f4034849d0bde1cfc19980af18c205062769114815f1cfc1998141002e054400a80050ce2145451a867d00d2127437284670092554c055808f000e003c3ee879b2a4602bc02b811b227d02be2f780af17fe31ba3cdc005002a1e6c642946919151e6e2f78bff2b52363239fc015000a19c428a8a350cfa01a424e86e508ce005c0248c692aa6323402a95a927e219b66d1952319950cce029801702a200fc3388015000a145451a867d00d21274086846708820124214814102561f5c3ee87fb001e04b4055830f189e525402b8c53238a566c62c41418ce200540028515146a19f4034849d021a11040248247048208ec0a08c592a1e31520a0c015000a19c428a8a350cfa01a424e86e508ce005caa9934904f25c646778b9118e501a60c581050be617b49cb8015167600142208017009219dc33e87230e1a0ccc034814125fa47143f1805700b2016c26a866d0e7e330c6378cb3197e12a418b89b28e7f005c00a80050a2a28d423381132abe52dc3ff8803033a20944308c8918e631d463e939907261672336c0170fc6321c6628311833a542a148c4252325050600a80171676050407b829082830054034801702a217cc2f69397062204b43fd87fd167617bca5688f10522050431a9600852335141df8d608283005ca478015000a19b428a8a3508ce10cc5b8879b27c2521a034c015000a04142208017009232840348057238a4892034c0171942324c9128017029600540028b3b195214540828a3508ce110402492fd238a31b402d819d194e109439f4005af6200546418005052201a454c85ed0be6520c9cb8cee80d300140a0823b0522005c0348a99052101a6400806900ca08cc2f685f31932520c62a8cef196a3a0c107830f04f24f6c40c81d9033a31d461e8d0e900301a403282330bda17cc54c8c9918aa33bc741820f061e09e49ed881903b212460cd92a082830014034806504660a4400b867f0bda19c42f98cad17663a0c107830f064e09e40a08c69054a4f6c40c81d91af22f54665819d187a32320a0c017052200145d98e83064e35ac2f685f3272e0f046994005800a5ec46328005002e0054bd894652762527c6558d9701ee0a444008407007e1f5c3fd8d9f1b16540c40d93c12b9e0764663811103364a7a002c291002a5ec4a3293b11002101c00b81590bda17c4002846707ea0504248892b0fb6157440d8529112251fc0ec819b285d2246203815912561f5c3fd812d061e51f2248c18d2f6105062f685f1002a0fd403b9465002e012433b867d0ce217bc07b80f50fc65234695840b1722065c2d795712f6635845e683871865001600a97b128ca200400b85ef000a03dc07a87e3291a34ac2488b912f662f7a002d7b1002a51949d88291028220040028407002e05645318a25125601bc448946509d632a2512c01702b200542f78491180a329c40d88a30fb615c41ff8a24980b128c00a9465002e32a465384a918da4ebc0cd81d894c75ec400a946527620a444008407002e056401f806f112215742758c0492f750fc055492b807e00f462644079532237a002c01702b20054a3280490bda101c4bd8c0509c6223444888a30aea24ac0028ca7007e01bc026947327e23212002c86b2a060014201863714c53016294801528ca362429785331b322f84662497b802a519400b87230bda17cc38680f701ea52346958491272e065c6548cfd0666358418b8b78880f05642b8889f10ea25ec07b80f50fc63624695840717225ea24bdc571114a3014a5e8d889003005462f97b08283005c0ac80152f6251942f685ef0be2366c07b8141222a10dc8b584a307ea14a42338c048283005c0ac80152f6251944008c691b3603dc9d88d8f00a600f43ed881b03b2066c3eb87fb0522) (ReplayFast.packedGroup 6 0x76386868b016a1cb433687450bca16ac3b8801d004615f4227801f0ad615fc1da846514621ac489290bd123a246c53a86bd0d2e236c462877704ba1d9434286370bde29aa2bfc07b00fe1c3405a801f0af613fc2b5868b0e5a19b43a2857f0eca23fc47c88f7118e1f3c84485fd14e229d439c892b14d617bc3ae89e5245e04644b48a0903ea4bb44dc492ba2a619b22bfc6350c6e4d74535401f8e5a19b4024851f0b2a24ac518857f24fa48dc4838a3f211213fc291870b003e454c535401f80f6007c20a9757256d15fe33680490a3e1654227874514ea1ce429184f909fe28fc2db92e90afd24ae024851f0b2a113c35890bd247a29d451f873924a91c3646f8a648de70d2c1e245ab8cda1af491780b5008a0124b4885ab008e42bc53a8511146225a4358859f126630c4386874121c626e41da83950de5167e2ca859f216a294a2d5c07b009201fc39c85ab125524ce03d804900fe24ae28f88f1a802149246fc04700921cf439bc6950c2519b63368a7a8e5317948f4466d8cda1ca439b968712811cde03d804900fe1cda394ca6f0e521c5c33688df0b6659c44a048df91be29d4395804900f601fc39484ff0af6147c2ca88f1008e28fc529892b24f642bc50e47298e5219b403d804900fe148c2bd966f12811ca647888df14ea19b403d804900fe1c2c394873d128259bcb38857b0b66147c2ca892b947e294c5188a6509f65dfa478c8df14ea19b402488f10b46147a478c07b00fe15ac2bd966f2dc625241d689332ece24da46fc66d128201ec024807f2cde15ec2d7851e91bb012490b47e38d1e4a52336c8dd0fc616540cd866d016a282453a889113c923762d787e291230bfc395852a900320044e3834513e11f8e0cd866d00f601e4022804900fa01fc28f83610fc607742bd84ff0a4a1ce491783a9033120061a58353134d1f8e024874128de1e6e39285248cdb1b1c03d8079003a012403e807f04de0eb4336851f0f3645349a2857b0ba6151406e91a305b21b8c31690d48f37012439fc70b0e2e1492336c07b009201fc33693450e6f1c2c38b875b0af6148a336c3ad00924d9438892290e3245341d6826f0d8e01ec03c801d00fa01fc2bd85d30a8a03748d182d921261b8c457465982ae3a92288c6890d2225ba26cc5cf01b912762f288dd106a49721daca530b7628c20e7c7372575050617d838b2e8d04a602c80550d0619e416e4115822a16fc2e38a2e822b24f42dd893e819f554c25491de818710dc9ab40638ba6509a00cc141080e030c00c80f3002e338c0b280e7190e039432c401981ca00141ef867d088a127400c94f70b5a52ea00cc0050032030c07880e718ee04a469483cf196e019c25184c11a6214dc20088770ff6557c64d40198186039c072849d019e04a43728c8d00b60064637806318f20ed463a8337039e059408a41cf800a17b402384d913d1018e294816500c6039412b81dd18da066c8e69252819f073c37283b5019e3234642861718e9073e3728445076a073c28880cf82ca111406788788a2300142f685ef18de323463a8c79066e27bc5d889ed0bf236ac1288c7289b317e4639449d818603c400b8cd30dce33b2203c00507be5a9a061c01718a200141ef80c2802f05040778407189e019ca4680e91896005c5c88c550dca31a40948c610c2e00140948c61079e56a46268c67033e14dc26c88fa880f03bc0a08017291a1b9463480e918962e4462a812918c2185c203805527e1101e00285ed0bde011c53f85f918a508760f0806700ca20c441388bf0442530c1a38646825312fc09441418e1a063400283df0e421492094c5ef0be22b6a060c1c90586036a057c3cf080101a610e8134802f03d46008017031a34ba00bc595002b00141ef95b6800b005c0578151007e01a400a80050a2a28d423380c1167630040948141080e206440d833318ae2d946304407802e0054002851501822cec0348c01015e054451a846703b2066c20387fb0666049caaf849d02224a7c6274407802e02bc0a8801501822cec0348c01028204a431a803f0bda17bc2888a992906101c3eb80b50c7e18ec6144141818200540028515028228d2288c01501822cec24e8005002e01a40948c01015e054401f8515146a17bc05a84ed222a144468f8d43048a014c21487d68a2302bc0348015000a145451a8467002e091c1e183531a5210a49e8449d80d2005c6018c568253005c060806903a604a424e86e11b391276094801700d25172094c017002a001428a80c1167601a460080af02a228d423384410e2a1c840b3939b18d204a41fb8333103207640cd89a5191a4a84ad489fc86671f943fd897a825302bc00a80050882005c6c79469247619b2060c6710cee01a437680152d020ccc00b80af02a200fc00a8005088217b42f787ed0caa01d4119824f0182445446f81290ffa1f6c24e84251a8a566c67e449d815e33ecacd8d4282530ccc00b8069002a001428a8a3508ce223409484eb084a34a41e18d428253005c0348128866701a400b80f701ea34aa060c01700d200540028515146a119c25180c1111a138409440c18ce200540028515146a19f424e8017015e054402486770ffa0ccc06084d486671ff43388015000a145451a867d093a005c0578151009219dca3484d701830254aab913e815f01a400a80171936)) (q (ReplayFast.packedGroup 6 0x7ce0ae811b2a4901fe0a7813680fb21748d587d11226161432e878880f70f0472382ad1f2d01e670e8f19055a3c72024c8ab21824342023c01d00ae481a01dc01d0b5a1d0419793fb0e4a4672011c04308e210ac9574021a482469c84a401d80460074023804900fe008403d8992804301fc00e899b00761cc400e807f130201f4010822900f226141e48a4f11f2570a03fc1f300f2008c03f87a112b507ce01187a100fe25cc0f9803b0046011c0248687276e14420f9d77b007501fe46f82e100760e4c03c807f141e30fc4eb834b142101fe46f825f05c200ec1c9869100fe534c9238a8280ff008c4838913218221a41b683c505ee0d0ca37407b8d2a4eda03cc6c30045011672482ad1f3100ee1588a74804700ec4e3803b0562272c03d803b00f226ac15889cb070e1cac011804529a501ee344894880f30ac401d89cb0e56008c03c8045921a2314022407980760ac44e592d7126e254a022d5c3134d008e01d89c7007618d402289bf0046274400e802100fa18dc4e182292c4d00ee1588023003a01ec03c807d00fe0d8c01d89a315462a7c1a9839103e618d402291cb08d6491c4be89070d364304a6a9213142d07ce0118a9f03e6237c54541f38562008c55183910e66491c48688c52b8627ea022c0470092184201dc07d00f60d8c24e803b11be2a0c400801d0076266c1c8846b12e61a6c9238907218253549098a1080770e44399807d00fe0d4c38685f50d12491c487890d1226231c42388c510d215fc31a86550ece4d6cafb85fb0eda1c043a481f3085a0c6c33186e3078e055401d866d008a00ec6e980f5124e1572336c0ef2896001c00480a926f2573a331d247122621a4022803b1bda4b6c1e393c128963bb402989250ab240522bfc3530e1a0e44923890d118a4a742bf8a6a893b0ac424e88df150d12761588a9b06a61cbc03e807b06c600744cf849d142a535442c88c505624a74549857f0c6a570c4fb457f8eb20074010807d0452487224ec2b1003a267c235893712ed11b617d94d528ee4eaa235c01d008e09e417081f524423dc21e4c023003a268c31a86372c4e265a1dacfcd1bba0a0c7bc43a784c6198a158c5af05610dce2d7879286cf1cd49a342b18e7224ca143c68d0939073e2398fd681271d0485b402386ce250401182e106e60ed43a296c5124221a404989cb25320e0437989f681270dcc0e78093074e26fa049c69701260e048de409392821acc1b383b50e8a5b1448e883d122a1794346909901261a5c12f82e105622484434883706e609e400e9221008a012437983c9050e0a140e980e908da3f1494c846b135e16c40cc446d808e012403e807f08da3f6cbca846b1fd202ac5ba87ea88db112c02280490f22127c336846d08d615fa336c3a5135d0ed61b980231536271c1d3c3a525310dce1b38279003a48844a082e104be1acc0118771008e0e3c84383a70e9a2a6c3bb81cf0d2e2a0c547868d0faa07d42f786b7093a28447b98f7508960dcc34243a792820d9c84380232d8a247441b95e71536073c54143679282008c1b383a72e9a25a21d3c9771536587c34d82df292e4a6413489cb2de628521b3c9410d66008c1c0836712ee0e9c131942113ed0e9e011922286cf0e9c4b98941074a254c1c087452d8a246485488fd073e256a011c8df0cda23fc1b383b5003a21544bf894f13261e0c1ca90ad121e231c9ad863511ba263485e80231312262c9ae899b2e0a265a46ec01d129e25fc856890d118a007402485a30a3e266c2b5909090ab0d9c336885512de254c1c89247120e42248af895690ab19b447f8855129242b4483908922be27a242ac39304be1acc1da8771248e27244878907118e42248af962d08d6427c4d3466d86ce007446f86c30cda253c4c989850e625b944c0466d86ce0ed446f86c30d1e1acc336896f141e097c768466d86ce0ed4361868f0e6219b48b0895a8cdb1cc42f287410d1e21544eb88dd0ea25d4c5014367808e0d9c3a0866d072e42da336c36700924be434d83b50d1e00744af866d130a283c35987312bae1d444eb466d876a1a3c1d0804925f20074a4b866d04ba2eac4c9495f87024a621b3c3b50d1e250447f91610d360d9c1c0949704d20e444d5436791fe25041da868f0f0a241c49b836691ff1cc439989488f0700743a2899a876b0ed44bd88ff0f0626bc4af88df14461a2400e89870d660114023935313fe09a4151839105be13344ec47838f0625a24a0c01d131d1e0e3c186890e191e0e4dc8045008e1ccc4cc894112321f3c3c187850b2a0e04b11973a93331d1405a497b876a25a43d0c3a12531167e1318baa876b0ed43a0804724662824348838d04c22eac00e80450092261cb4887a10d6226221dac9b911be00743998395076a264c96b81f5121a211c8cb8980876b42b4483908922be2874856890721121a4402280492d2202d44ee913d224a28fc2d983b50b3e482a4a4c8df137d250600e804500925b1489a89870d625a444c443678d662824131838706cd24de34d921292570e44aeb48ff8d321a6c4af46c38e8248d2336c0472c3e0cac16f8343187d17f63a883870d8516ae46a9089108915fe022804700923ddc6ec8fd905061e447e2412b809e04aa011c5b7252100762d5801d1439007e0279286803b007452980b50cda279408c817b1411) (q (ReplayFast.packedGroup 6 0x2b72605c5bf2e05302614185f9165d17de33a866f0bed301686981ee980747dc8fa4c01859a49943424bff8e660e2cbbe4bf38c6a2f7e3a2975c97ab0c1410746398c724dda5dac133132d2ece787942f2055118e2308462976306247934bab848a1572476c2f90ee613ec09988ed109a4daa5c8d09125e64dda5bac6af2d9d2d961a3874b0ed12cee0cf833a95b71d441c382ff2bf656d456bc90725112a9e8848a8f21ad2a2e12a825b06611e262d78a8b0f1230ea54fc34306611e262ca85af0b5a13e428985a3184e2a2c54f8aa715ae2f945e98c2f0d1e0e1c2f287310f12243447782ff175d2b5e5f28bd30d1e0e1c3c4890721822b5c5c792f9166e47845d74ad7870e1ccc17d90c8954f2a2c2d18c230b5a2f9422785af18761a3c27c8595154e50dc3c44aab91561612553ca7d07220e4c5c78927166d1e263c48c3a954710b41f24a9f951613fc60a8757175e2a2e54580b49527591c5484a8f8c965c2a545c5a30b5e2a2c2d684f909fe304c54d8595151e24648a48a92953716dc6104a93984248345f14a8f8e8a30842db87a29517168c27f8a8b18121d1439285ad0b46165454996c516b22a3c9b283ab23e61e8a549c72b12321f3c93e8bdc951f168c5e3811917492a2e39584ff09f216b42ca923714c62f6a306d5d10a410176133956a801b0994306400b84ae094c14f4007801a002c004800700ba4f7a543c11329492a0e07e94be94ff053c213953e92670e2c4994a7b80b2078c5044809848e5e42034c23710121fcc064800f002201a253ac251065929be21c84bf2b0529ae383836894cb4944a4c961894c7113c5388597286d294e1c3914a87fb545404883fc8133026405f4a3f8e2e4c3251ac39706064d0a312c62521ad28c63b996a0944b3e347c386171edd288e48b912d2279287619b9110895f1d4c1ff86ad0b6a114427d91b5095d007600e8c0a88c700742314a17803a30da50ac01d22f10cf600e833c8fa700743e94413803a104a508c01d2d11283e00e963a94130074afa4a03803a57124ffc01d2ae927f600e958c93f700748e249c1803a27024fbc01d219527c600e945a93db00749fc49e9803a4b72285c01d0a15279600e919c8f5f00743d749dd803a49aa4ecc01d24cd275e00e914293a700746d548eb803a23aa4e8c01d22b1272e00e9146939300748a049c7803a43ba01cc01d0071023600e808c839f11dc0e749c39be209fc7c249bf8d72598a4dcc0a508c926ce00e8c0b12fd26be344872d22ad26ae3bc96f08613007438f830b061209a43e949a784de468c04e82dc934b1ec476f471d8e421c5c38e870f2e5d268e1cb8741124e2c94049852104a654da4cfc01d088a46b202ec03f00b925de34d89768523014c14847f582c61fd2199c0ef0665064607781908f4b1dbc3d2499b80825e6a4ccc72d2551265e3a5974e93271dccbc541818146060209ec5d50279263e3448f90931b03f4b9a498b8b963042277c45309dd26262dc918e8933052424c46638202198a057c423015d261e1c99332818303fc0604795846a55322f8c5f10f29261628497369137173c44d498181ce4d624bfc74125d90cb63a0832c835b06b4a23497d8b9a47524bdc74127c525de35e934a906710a44194973838a5cb24b7c7552bc525a63ae943292bf1d04885495b8ede59324abc7332b75254e3b9964a929f0e84195409b9676026a1f1c01d089209646d54023a9c6479c346401388e20f8c3f380ab000e004c011429181ee0a424a4c1a30292044c29b840129012506555838707262a9a49bcf5120ae068473449338f9e42a417d93f30cbe0db2493c01d072e1d040bb90b70402450248ac6a10e7a0fcc85782030a4a02de00e83f30a0a45048a380b7093d1e7e3a795de822b015402d811509a61e7c2ef845d2d3d23fe7858e7d033a3d823cfc915022a42cc53e805500b623fc26985b3128a295451086bb0f3e165c53c908507020e7c93b8a0c8f3f2494536874d0d56113c3cf89192292160a492c75d2c8d24568a7811491ff19bc33984d4822b045453e48fd8bc6448a46ec1130292337208ac8dd0229237e34e81de91bb02d44f3811910f705ec506484382b2055c3b441158bc229f408a894514aa28cc2288855108645c448d8919118a452443d805b00ae0674466ceff09523c0a43dca5500b6016402a80571c7238542c386f90dfe13ec52185610ad602d498d89e690ab01cc03881dc9087016c02a8f571c5212a47a9483788860fcc32a4181803a09cc0c044d194a2492c12c84ed0d76114c2688bf3087a429a24bca512496096427686990d76114cb0c8497020a0f7c00291392d6a0bd2400c4cf09921a12198c74106611fd69d281dc8fd7057c09f81450ab6047a3eac64f247d1e8693280e101ba13dc04f86bd2afd1e4e00e951c8f0708dc027814f086a210a386c0ff254a037422982ba88031fd443d80cb002610021e7c3cf08460f92361c03d01e61f62346c1a103b119b601e80e70f95198e25f80dc8c330d4c0964611a4c651122fdc77d060650ea22fc619119a12ba09ec01d0d921d7420a863313a6117c11391590a1604f42b445c18b82171c56b457f87863f3a2a5c8c5109e1d2c1a39755067218d4b0d4511803a1c7c8db917e893b0be41a3836688d73d441e18ffe879304042a5432f837e4a82158c7412835) (ReplayFast.packedGroup 6 0x30048524d01831e34a267fce611f6112262448198972b2e546804cd199a233fa5cacd0f172a3b62738c4ad1ce13a2e22284949d073c147d98337203d39fe75e8f409cfb2dbc6944e7993fa309273ac861100531ce72b819d1dd5182e639860b0d0939be3da8cf09cd70b3c9494db581d203bc6da4e61866e3c02721cb6116b2165c5a64d0d9a1a3d62720cb9f018e2d1271cc1e9045138de22b931299a303d46684d058d4e0a92671cd0519c500360069409054538a67ef8fb3203e3c147148e7480d303ac0344e2981d605340344e2384723eaa70dc3452b7d385e5108a790b2e2952707c2c3233d34a66748d289c0301dc039857a9b8b132474e45938a02164a660ccc11b8a385a6e8c14d1ba137963068d9e9bb70ccc9d04bd597aa44126ecc9cb185636225eacbd50655374e10080389ba30cdc03441ff83fe3b8a6e5c1652a2d334e0278cd29b8b067c73f4dc3860a0cc26ddd621076536ceaf980349b5f00dc1144dad8116493a6d5c259189d362e0b38d8a98ab092c62a4da38ce219fc1534d9f8a0257cc89197589b370a3414c86849aab19cc98c466f8cde5c32696c9c91b35341e6838d2c88771ccc5c5441d887610723b6c44107e91dae13292e08c531de4b1388af1aaa18a237ac76b0dea1db26cec0a101c5366e39e950900713666a8094fd0305365e39e93e4853b274426a428f853a0a3a417c673105d363606185249b1751f42bd4d89807227241ee4d878e7a08426c2c161194d360e0298051009a38da6bfc03f008600f46dd4d159a2a35fa6c0c19d1cc1356e2198d3e99a7014c6694d2d9a5a356c7424c8b8bae17340c1422f846608bc6454d1581ea34526bfcd1501f203c46e54d3388ca00d6018803499e30dec3934c57800a0a7c62b8d231a6630246784d7d9c1235eea3c80b49aa3354411f82471f1535e67fc8ef5066e3eba6bacac51aea2b726bbc0b515622b9c55e88c915c5323696f8c8d25ed1e6e388879a9aeb165c5734d73848608dc78c481d81ee013c0a5954b1039358607a94b6999303ec04a8cc9275d2b4e27f852495a31b14567c4d709a6116c20d4acd895a403255bcad3159e2b4455b95771599341607a8d0499c7341407c8ce28b3b200c430859c8323067c0c84d0782a2341a6adc14d1d2135561eb84169897312c0c14d519efe09048134d4d80b2092c0464d4b9daa11c476b4d479e4e39140ce8eda9a8b39a47a8819d1df9350e07980e71ce935063629685158534fe01f94888cb331c432c4d31813a070c0c14d2f8122538a696c15302a2052475d4d2b88560f92627c055189d34a67938fcd077e3f02693cfe70a623b6a68fd0e92b2a0eca68ccd1920ea10a48324d19886610948364d1784a2095c1954d159a2a03bc07b8dda9a2b37140798f229a2727448614cff99fe386c0738dc49a23344468980f301da36b2689cdcb01ce388a688c0ef01ee03a46d94d0f833a067c7214d0d9cea06747824d0782ae052c7434d05a71a43747204cb39966380a66fccdf2209340670d8eb903463c9267fc0ef01d236ba67ec20507e933ee2339552954b26844fc90bf154933e60b3940699e701cc1b04cef9d0e3a440ce8e0099d30b7c93483c1077a3ce2673c72b14c532de0a88cb699cb09c493782d699c703ac7114ce180b610dc0464cdf84a6309266ec75d21ad33562999200997f016465f4cd3809a383a668c0eb01e236b2665c11302710f66961841707b21492664d67101bd331e1408c6c967f0a0459f4cc5886a04aa661c09119012c3e0a88b0f025933060d0819d1e1932fe4fe803903c6309265dc1a1033a3a3265bc15502923b0265ac14b02b23a2a659c19d1d1132c60ce8efa995b3d9c1e09048995717e413f8b2e99531c948824ca78236050a652c2cf2811328e0df9164993b1a649654c9baa6215ea64cc8fb270a557a64bc1610af5325619b89ee99271de43bd85de8cfb1ec43e1449b8ce219f424d4c8d85264b7a645cc8b191a091411b8fa2991b322c7c7823b1f7d322e11c824704863e4a644cfa5046e3f02643cdc30472371a642c6850b1e2b0a641c2472ca10d3e1a7833b029e1da2034c2ad00d13206bb580a883ff3794727901b201a40047518423095a07fa63ece4509523f7263cd0730956129c7374c77847e090c7bc40138856004a63ac42b02550ed61da89c39ba2270a615c3eb007119ae10d85c307fe19aa46dc69104be1dbc22886b51856236c458890f240a1be499b4c2b8e061bdca1a4601871a0984348860106d92f5e45590c12612423a5e7c16302161e4a288c7230a210e261c4826105f642b4adc8906864b1d0419249498d222f3a335c0c70d6a468461588510cd647620ffc0e7129107f624c87ff0fd220940ff81fd00ca2f5a639c1e5041931c60aa815902b63a42637c43502b21572636c03f291531a6304958929c9319e07e81bb298a132cb064c65820e10fca964c638c1253bc95a4c61820201540b387928583078c160805908861824884828b139653d262fc11329d531663b797008f3f0bec1c187330f3d312e0178c4a98ab07ac1164c53960604cc58f4bf795c62fdc2de8c1c985330a45934c3785f630da627c0ff011931366058ae9182a16e46114c4b805a0c3261bc2f9173530c602c824f011930a62db8b1e984f19cc337805500b6136a608cb850b6e2e02605cc0b2da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480a350d117182a2ba42e18bfc8c271a843094e9d8d121cc4964428b85163a72765d0791e1614cc8344e319c623b2c0ce8f169857044cb61449f8d4e35548ba849f04d6099c6154fcf81863eaa351c6a32ccd3d8608383e09eb310fc21c83dc9e3f1a447ac4ebd8e8a4fd43b34dd38e5a1d9a614d40f28c61bb2049d7b101261a5c842426d8a021482049c09302f609b2565c6ab05d71a4478f426d84da05c4049426d81260bac1368bc317a62b043a785c51f9d09b675e82eb012609b45548ae915ce1a4478f86b11596117493f426d9d7a374c049826d185230549478bfd0b860edc81a4c29a51e3d82136cebd05d6374c0498c1318762cd42e282611852359c35e8a0904da438c5f1869326aa4a3c5fd4ebd85d6024c2d98ebd17862f4c3a78fcfa7ee3f3a300d0a90f9e180275ecdd305d63af48218b3725ea46ac48989870169410e2d988569d7b30ec59a85b325ea46ac4909373016930a61308ebc85d7374c0498c29141200bc13382eb076e25dc071971515d2445c81a4f61a22e215a614cdd3012630a43e190389d7b304c5e88c3b16c21d3c7b0836a9ba74e8c6e996bc9d1b0e1cb524e73a1ae0794169827699fb02249dc4c298ef6178cb9383b89823099c01c481fac260ef479042eb8ef6461a049c2eb0126207c75e8c112085207e04982eb103e30a475e8cfc985330a41c991ee99fb1f0c83f481f85d6024c40f8c030bb63d7c1e090531fc605bc17683ba903f0bac049881f19fa177a40fc69b06124bbc251816f189a41dc83f8f5f02b20f041df8fe3204a1b9c61e832f20e239cc7098431103e13a2730c107013133f634d8309038e4bba049c2eb012630460b78c4c8127024c17587c31d7a411a049c2eb19fa1e0473091ff0126374c1c88c1116f22e0493c8b849cc30bac67e92ff07265ae46148741164a4c3474687c31d7a05bca1789e903323d94554910f2a0e398267ec2eb1826308461d84fb15361d3c85f8be3089e41f4049d6b9261a05dc28f89d90126140c4e4808519f941f683e909b17f541f6974907ca17f304c61d874f1536308427d82eb217e5ae43a08b251d1a1f0c0cc8ebd02de3d9457393af285e398285fd68b17f64286228909ba4ea5b2283ec2690efa428422585869d1b1df4ac089e90a41374e98687250a0a140c0cc8c25012e374a175c7c3213641043e180b520fa411c2ed84a30bbe066c7a08159208a0bac5e18ff91d1a15b49d484ed207d0bae3e180b520fa411c2ef82eb03363ac49e481c11de541f685f82eb1806128c83e8f40a13702d476c872b070e43245e18bd321362f1a864c393070e2c3497f8ff8a187542c758507d989a05ac83e50bfaba62f4a83ecc4d02b241f472f8d31207141f60cd80e90d1a205c83e8ef3216f06fc81c4ed99db22f42855c1012ba93c463688f10a1431a6c8ad4f939f264dda84fc6730cf21bba7c5c6bb09da3e2c9255099978e0bac5d2509397a60bac5d7508f821e1bba839cc2f179604645d350638eba5142813d6b3178d2be618a827f15f12f9e5cf85bb17492dee5bd8be6a01b1d1417d95db21211e8608087a0a0032ae45738ae12aee2b8a7fcce8d17793c4636d86849d9f3c0478886171d9d3f6606191ed22293f5e34c845913c93ebe3488fae9f9f1e8c48c90a90f9e3f3c7eb89330c022bea7ebcb8d28162cd27e7d73917a13f1622484450dd93efe35b864f0c593ebe13091809f571aec26d4fa3888a5612745c4411d15363e002842f0846363a7ccc3532432502c13f8f9390b2211c91c4f919266219485c4f8d86962e6a7c5cbef09a93e1e02a805b09a53dfe35c969c9eef0bc4179808c9ee712043774f7197a22d8485f8bac9edf1a64b664f67a18246c27b0d0ab27053d663448b2e9eaf5e145404f53a4c20aea79cd55327862602792c165235d389e2bb857929f90b1628396ea85730ae416286849c27389c7098f09033a39ea6dfc11916890c9619294fe9a97352c6df4e39859238e2200c8fb0802202a09bc817103220143f293c7026d343e6878e619cc25d7a761d0b31ae90c2639183088d1b03a4346401381e6004a011c0f70045033e21280ce98ff054463f4a158b5a28524bbc02f12ed38367068ec2962b03cc58a4ea5a6223a9232cc1510cb133ce03a8cf29e471dccb324f138b7a4cfa003c0ef000d19b6026866c8b8316ec2e04f0d846a4f120d3c5bd034d11de1c395f8813f027c23b4e6b838639aa665c149199532d628197ae98d3054465a47a78d2e1e9a12ac25518d1115611a95aa87db11541f64f038d765ab24c2c45b13091ebe1bd87ae8007053c001478380821e0a77fc5d525a5279639289e488bf1ab422f407b878601ea067c0f3019d050639981409df71ccc9564c7f81de31fa209c75d0825283e3a08a0e94231a9c5084eeb9e2609fc6e34e13833e06847094ed985d62eb276bc75b2cf13b562ea875b2d0a0724a6d446b88d63f5246ec8dd1fb53b462ea84d29d8303dca5b4d978d0607bc4e84c2998522cda23bc2cb21ed11be237847308ee4002104c2091b2d39ce07b80e91ce53af60b78eb982f6177a752d40904620c141964e9d84a22f52746cbc70b2e2f425eacbd504293a0e08092a49ce339c48314e618342067c70c4e2b91ba3ada63ccc79244e41ca309c2030c2538a67418e28998333047154d0f9d8e3d940d18e2c9803) (ReplayFast.packedGroup 6 0x175c3e1401d8e42001438a8019002e01dc43c8fb9214e01c402d80590cee19c42d6801d09ee17543759167168632aa00ec043000900662d78005003a01cc0388077002e15ec2d68019035607dc27b41ab800a007403b801700e615ec2d68019214e19dc33886ed03561ec4b07818f19b106ae002801700e601dc2d6857b0f86006629490a700b6363c02b801900e2015403b804309ee128c6768ccd191e364c657819d0801010e8538b7e802f005c002401d80b6015c38a87211f72380454b8a42802f429c02d80570bda17bc14d8a43219206aa002c5af002e00142038213032a00741518b4300863142151d14511d5084e4fd80178b5e005c33f87230bda19c420382a50546084c62b8c25199e2bda151c0170cfe19c420382a5000a1c8c2f685f307a6309415186e12882333c57c42a3802e1c8c33f8671080e0a942f985ed07a6309484682a2880f064c0024017832a00162d7818d031e2dec4fd801d000a005c5a180438dce126c2fc401796f6095ca9b8406800b27ec62889fb000a010c6768caf1b5231ac00b8151085e3024a4a9719061e09e49ed8b711532346a628cb4318112dee33f85ed0ce231740c7818d054a084c62842a38cfe19c4151956f1a6a2bea2fcc00507be1c8c2f6832d1b461c4c2fc968d16f634ea4fdd71f080d1e36086844513f5084e39185ed0be61e341094c5d831e101c2f685ef089253b4a68478d8f1a441257cc723220a529c24d800507be348c6508cf718ba5a3457c8d3a8bf3001467b85f91ad53366a568cda999f00743894cab800a0f7c2f685ef2f063d5a604cda3000a17b46b78da918d630246814c5198ae2bdc1e08da3000a17b46284af7800a17b462e8cf7195635aa3c6c00507be19c42f9825326711c4e57b87130f1931466678cd918a2302467550cb8d2e507a553c74100b22a9c4fe832ca19302d4533863714d9423633b8671211a1baa853c07700ea429a846d39b0ddd2fbe35c905a90031404978826c8db31ae436c44c98d721a6426492e11001132626486bb09821b665f786ee8d9f1b3c36c4c93992642327b9c7790d723db634c8f730d09139e34a869909ce518c3784e8f848e08e411f8f6c9b875e5c6e18276846319d40f482309c0f27242904d9d8ef6439a644d0cb19112afeb4d8b0295773a3c0ce8e0690031a144008d9c956b2afc55a834b157542362ef91850bc53cde35d8685096e1bba639cc731e6d41be25b8f10a0bf109420192d109d13d3e0178025005a09ac3e94e67a982448270fce1f1e5132c67338cb11e9d416e37893bb0ddd4166280930a9f771bbc37886b70ca9150639c8541257d3dae2ee957b0bc13da6b48845322d63e2a798c6b90d761782764c70b21193a6e00a919c82ff05fc01c4e9589fe536c50b85629d131d149ce8768976f1d2c5db4e85838e0dfa738cfeb1dde0cdc7d34db59b6a43246e64e2f87e61cf42914231846208a2701c6752455374674f8fbb062a3dd23eac7d5062a38bc7648dd11ed51f567448e031ba23a6a118c7d50461388e1238e228457189c115470f8e1e4c12736c03f007a36e25dbc747176d31c611e8243046e3da2634cc6918e11c3e385870f0ac5000e02780028a8300542a04cb79ce2129c2558e6c98e332dc86a814f1d09196632c905b20de10bc82c46598862417a0a9c65918e2054a163c0df04ee0b1a0a9c1531e61301660282a282a7054c0ab8e94a0bf10ac219905ea0b710b421a905aa2bb1d448f5915ca34302d45c78b6d02322dca7d5c4310ab9365e028804d1c692e0e7d584d31b2e116c4e8820328c52dae5b5834b17054676242851ea31f0d141a98ba2a30f0be41a2913e8c471d141a982fb2832188a20fc41d083d2d963978b6489af03648e041b7836e135a8bfc05500b63eaa26bc1b309ad28c62f386af146145e601b841aa2eb179c17c821b068a56c28b1c72b260d107e8dc841ea2c31abc997511f85c2097c1424bf98d5a0d261ff8887119e12cc5fc8348a1a34e2c9bd936d1631074665381d0a11b1c5c29147658e561d925e2c15f27d914b63a2874f17891476395852c80fb5e9c03e908d223e434205bd0af0a3a080c05b515f840655728adc7452d89456642d91b08a5b0bfc2969766a2af4304b2a9728816f1a9c05b50c78bca3162296d0c7149e14b4426899687af0f5c4dc514bae4647828a3c72f2825450eb48916b1e05450639e970aa22f1a54bb2454b85f2152a34fc69f222d44fe3ab821b23520d2289ec4f90a4144b60f890af183519a63348586a24b1f44488936c8fc71ccc3f1511787e61cf4a275111a0823bcc298904688bf0ffc22f46698eea19a2885c1f12ab944263e79101a48e1e143488b2e98b31ccc62c46f58672085cb1386350de943f66198b6121f70d2c14450f784de5d22877d761121943ae35e82ed2c0d3dc67b88c3a9ba303ac6e850e98ce619e437450dda1be5a7a86acc69196e3a52865c23904863e52864cdb501ce38b224dc00507be126a55fc353068a2afa1a0c34122c542fe5ea83290429426e1e894e48413030c1048ce08ca7194c328808ca10b499436f86d317dd41f627686bb2a22518a83cc443186141de33180312a8d41c60d08c7e90e319bc43850698cea19ec376481f903e3cea61ccc391fa9410e82383c11fcd3f3e0828d9b0131381665d8e049e2f53d47e74f0b8226)) (q (ReplayFast.packedGroup 6 0x478a108c3fd1b72321c1888dc083ff1a6c4df89e505da0eec17889b91d2e00dc1ed84ab03fe147c2918d87219d07fe17683bb06b61a6c4df89e507ae26e401b95c907b63a5cacf82f105e63c94aea91f104221cf464688ed0d4e07fc704902b07e2402a353cd031569084634d8211219e35ec7048d75156e32dc81244ab85e21a6c39185dd0e7a0844867851f0aee15e47bb44a7894e395480d84a92025129e2558e4d094e393a255c4ab159919e638a8ee48bff233470a43f19bda546472c40cfaf3a400200bc5ad0cf20e7413488e322ee094405e877d002e122c6a1851e802f16b41ce816f22ee02f400b91670331005e05e85ad092a0fc450a802f04d20e740b781730d4e19e44d38b7122ee1df4386945311c6079c0bd80cf0bc238dc3da8529015a35ec4688b77002d16de73a955e819f02f42d6849508ce06645bb8f25235e1c3c2db92c31af6033a1f8c67916e21a9c1ce8a1502de00bc8bb877d0e1a514c13488e303c6080c0f381f102f6310c6b78c170f5a0d6c2d6974d017a119c37386e3016a1254b138d7b07be0fc4056911520023ddc4688ad5019e2fdc6ce872d253a18dc46185fe9b3b2fd42e18c0c819f406c6f58e55019e404a6b7c39d2d1d16de2d985ad11a23c9456a8f150f6e16da6a1c5ad1d16274c4684c879b6e36f4643812a8da7350c88e46798cf21b4c2d692d88da71b4c8bb4a1584d20e7405e8a1527292f5e4a58a49115a296a5a7d69306fa366258dc8170ae2019c0ec4b19972e2062580c04d01de00f4aa04a6b8892023412d967494a704fc74a48499c760cdc70c476186761d8429d411f823e47c241ccf191c6a067476640e38a3a038a1abc84306ae0f1a1fdc3fb0c761d7a409d2f32eb91d4625590708de70e541b342858d22363c41c82848caf047c0a344cd8b862d3a1a7c4ff0e7226aa15ac38f2bce21241b342b3a18229ac5eb429b870e098c52986f70df6254c8ac41f98c964874a2a955c83c32c6c58c8b010a3a2c120d4c34f0ad60bec1c1872f227a19820d3cb6f13b104c63a8873305f20e441a281a703524b5c92387850cae44d48ae891b124204c4423884f10d2465c18d8fc7217208f40f081f90c86573a0d4c751121a241c489884f211221a49b588d5033e42e20d3c34507221ccc26683c50cae5094432411d828e04746b740e3870e098c89390c110c62164462884f05fe1bcc39597672b860a6c17282e32df1028697080a101c5007e2de84510d6a031c9b082630566069c42d885d21e603d441e8887102613f415a8f13096206a411b84250296007a2d3c2630ea6086c2d34d9badba265a6c9c4fb0b722f5a6c7c6910f09304639c8d9e95ab0574387441bacee548420d4acf82ea57c41358c108917122c23f8684958f053c08993ca8e2b14cc29890128b831aec56745b795aa1c5456a85c10b6e16fc5634d6fa85e44126b5c69b13c93516ae394ab2c1e0cb239ac5e50e6a07da6a0c34b07220be418d8d1f0262480269dc3031a76305a67bc69519ed34ee1ce8d35831a4d32699d0eb15ae49948e04d238612305a68fc74b26d1028605086849a3713fcb394d03a54a343a67bc25d0d0933c687b8a988e2b170438a4ced82024a12002c0051b391b6600286d899d700147a74ce5800a41ba366c0050d991b3e00286ce99b700147b64cd9800a3dca667c0051ed1324e0028c92899300142644ccd800a3cda163c005058d2f160028bc4995f00147e74cab800a42fa650c0052109323e0029778990b00147c54c6b800a366a631c0051cc131760028f108517001414542b9800a0ae262bc005211d0c960028324980300146004c51800a3712305c0050c15312e00293ec851f00141474c09800a35025f4c00519092ede0028d1e9757001467242c1800a0b025bfc00518c5026600280988fd700143f5470d800a1c32308c0050c211216002848496f70014bbb47a1800a1e824d5c00513552b7e0028ade958700145614547800a151a3e9c0050fa52dc6002913896d70014b5a4b43800a439259dc0052b212be600296a895ef00148714ad7800a5772168c00505a12b26002958092ff00144bf44b9800a12e215dc0050575048e0028122865300141944a99800a51122aac0050aa92a5e002935e823f001408f4487800a121a056c0050159043e002810e8f5f00143d749fb800a42922a8c0050aa1279600290f0934f001487f4685800a1a12393c0050e4d1cde3a082050e6d01261c38048802f407c8118eab1dda10c400b48ed800a1de43d68cf090af0fbc10741ab8e0e06aa391c0050ef239ba0bfd45302fd1c863b38bab0ed11c565f485c51591184e002869b0efa3d3c39e86131392148a351d2a51a8919fe3a4834b02664b1c19f404980922b5a33bccbf2bd519c67028dfe8c47467c00280ff1ea518667048cc10ec617e62fc8e250342067c70845f99cee3d6a2f9c34b016917be4278b3a8bdb463c5b545a58706188a24dd0dd09a501f61c3807c880f41f43784401a4a23c5a00ec5ad003908c69da823087fb039c1fe43d3870e215a1a7c38320190c2634d8308854b1d145db42a38b4a1a8a14dc74b069d084e35e89a683ef1d5c47641ab8ea65822090c1510c31007618389e48033029469940158242312a002c0050029005e0899200800b16bc00280190e421c5400b807710f23ee400e804390aa) (q (ReplayFast.packedGroup 6 0x62c07d95af03fa30e4a6e8c01091e35d20b4c0231fc2070c722830909460d540b48fe7095a0b547ee92db282a10721aac3090946062c7e680231fc207f40e1817b02ea0d5422293e7017a486c4a043559d42391407480231fc2070c7ef8c7d09420c4476d43099d42391407481ff03fa1fba0b4cea100463f84a7d8edb0226391407483fc80473a84011816906aa0c2461c416981de05a46ee435583fa0f6c197835487b70c240e98d2886133a8405a818b1bba03bc0fe830906ab542c76d430983163774077803d0046070c0ff81fd1286376c587818f1fca11cc7ef83db23c655042948355285e3f020b4c1c301d2391404a83088047070c0b485291fce14c476d856b03a650bc680802282d315ac0fe802303fe074c192850f1db6063c0b44517865e34a2287c1fd0a1d0c96407880511522c6a0e1c3251c8a070c7ea446982962c6423444858a5e478a192c4851e4e3f540df8edb038e3f9c074832489c703a40c7818b1fca377404894f920e23f6c25184ad09c63f72115c43d0456189c8bc450f91f63a82275c0530466464c21384231fc2139628a8fda89c70f442a6950c89570564248c4352a8112160d78fd488eb07cc76d81131d4111ae2238c3088d307f40ec40a9aaa62604a8a809108d211d48c580a887fb07f4a5b43f183123f921f3c47309c65984093437ba7b2555219ac1851bb90cce04e814b03fa044ca5b93d501de1fe46ee8805031623ec29b8c391fba070c3314325aa463a82178c4bb2585008e7f081fd1fce008c76d8531158e3a82011cea10236074c178917b0046391419a83251bba52649d7818b252e4a3cb7f432583fa0bc47f28fe1004639140ac80ef1bb6119c2398fdf19da4a3cb1b8d748047147c7f08fe702b207f4074868d296e205c00791e50046032c7ef84a3095a10fc6328fdd1bba4b0c1e88ddb09fe119c98542f19fc205640fe8ea1064a3914074950b296e0bc476d800f1fbe07040118fe6864b07140de8fe7062f3b6c2988ac685e305bc1788ea103163f340b681fd161e0c3c18b8f7921da1e64b5e42f19fca3f840ac81fd1bba03bc0ec8817103247943f2832505e23f9c1998e4501225454aa994f9094612b42338fdb1fba030cb8991148667206c45181bd1db629fc2988fdd026e119c53743259fc205640fe8fe501de076440c87e51fbe10c4aaa91e31c8a07140de8d2685e3071c7ea41fd8336074c1788d471db6067c7f395a91fbe0c9404e8309009e3a8408996c305e23b6c750811306f637740e98d47033e3f9cad48fdf064a066c04e83091faa0ccc7f2818f07ce3fa4ae787ff10060fc4454846708e23f6c0fe909b0a2a3f7453f8fe083fb0f9c7f48fcd046637747bc83b5062e08d40fe8f950bea0b3c6d7940e87e3223c27543e7848208ec7bc8ca51f290cce1788edb1d420dec6ee81d31a8e067c7f395a91fbe0c940cd809d061211cc199888b09d50dee1788edb033e3f9c0e98d471faa066c69b80fb2b5e5264a6494bf059e0b347508fdd1f2a0dec11a8f79051e0f84233848511b90dee1788edb03a6066c6a38ea10226067c7f395a91fbe0c9404e8309009e5b0a192c431084a10ac7f08fdd1fb6132c2a292c285e3066c17883251fce06847228fd5066b046c94f81d31a520dd40c78d311b6649fc947851f0a02448c930808527ad0c961788fe1066a14a42ac8fdd1d4200fc1bd842700a607fc192855c86f703dc07780e91fbe3774a358e44864b066c19a85530ab6046c69b823309223f04644824718ee078c7f486070e4e18841f3837b1c722fa419286730c0a32ac147970687cf074c23543db885a109c7ed8fdd07a24f4a090d1930ffe04848e7433583364592184c0e501ee03742608fde85e30584108c19b23f907fe0a88ea082d334a41978c3882a7026434a95b2819f1a6c675405d82de05dc0bd974d002e0e7402e93630e320c2406796e92d6e1f0c82b40cf8e22514c178869b04d23dac79886e313ca3a5c3cd9533219901766bd815302de0bb41dd839d02e6005cba6817b02ee07fc02e85d322ca1a6c4df89e5096e1ec437484c50f6a116c3be82690fa6567c17882f306b605a4309851f0312433c0f180b50c66033a0b4cb1329ca05a40c282a682a705bc17683bb073a05cc00b974d02f605dc0ff805d0ba6459434d89bf13ca12dc3d886e92b3e3c94ae581531af640a4bce8d7482a7145c287872280bb1a6c0b789bf13ca0e740b980172e9a05ec0bb81ff08b61df413487d309460bb41dd837b2b3e0bc4179835b00ba054c79291f10422134c50b85792ee21d6496d86e329d2078c8678d7b1c1235d46a890191e66401440e8ee684233c94176959f05e609e437391890e7e06343538e091bda0ff472c405d85da01745c184d321a61b94457405d85da030c39e805d22be189c869415385da05bc1dd839d06b605cc00b974d02f605dc0ff84a30d36567c13c86130a3e06340c490cf066a054c29192550e2e1c748c486e70dc608420a9c1531afe1c2c8c486e70dc6344432c821122ca14a46bd8d9707b613941f38dc70956478a1f3c3e71f363cb48048e4b07e208ec58044e5a03a3e7c797823b18dd12ae6e38db1034237aa1f8cf2d1c96068480343e789ca11c400983e71c3a395c3208d9487b7400c80b8de709ca3942108c6591af6344470482111c1638747288e550a62) (ReplayFast.packedGroup 6 0x12ec25083b102de1764203875b09ca57949208b2f23565b5c48990d10b2a42cc23e8597162d139617f8af10e565d9c527856b109a13fc6cd44e3897612841d8816f080e1a441708b4723c246ac48994d3016912464868913118a21a499d95c306ae12441e344bb87620dcc25d82e116c112ee1b98b3489430ec41b9816f1d1a2cd41c282e11691088e3a08a9709fe088a23ecb0b165243ec59543738f8217644f9870b0d2e0dca23ad25108a61b143bc8a510f7a492c26f8259272631ac8a14407ae4a101a234c81329a9101e5d68407168a02d41d880d9238245f4234872b17422e74581817125ae2e94483859709f6113c555447181ea10d4b2e4469880e59bc5a2440782de101c05a872b174e2e6c1c382630e7a0aac47392a7174a2e743478a7126a6029c4878b6d05ee28c4b178ba9157e2c0c325910b0509101e05a82ab02de1cc43448b9b070e4d4ca6980a716da243417b8701118a10745d48759080e18d490e9409066230941a183a1157e30fa203c4071ba5107631b929d080f0d0c4af43f18d5e0fc21fec74113fa1c9a1f8c755043618721edcba909f6179c62c43b59b5a54da1cac6b915ed0d56b089370866b0edc8df43339e9606146f943178b5a5a2a189d7810b2e449216acf471b023bd2045d4232ed20fd2042c0850112022c52942498e5e0e3c97542239dfe45449ae8305256507f606c85d5075605f4a29817f081e344a08fc11f0a9e4c520d4c7450351029ebd1878480bb029c2d7873900ba5bbc57440a7814e2ba402ec0b500ba2b0408c8abc814f2b9c02e8ac1128a2af40fe8ab9014e2b8419e8aa903ff02d4395964e814f07f455c8abd15ce017456080a705aa4fda053c1ff158a2b9c0fe8ab9157a01745608d75070e2b7422787310d121ae402e8ac11c7a243c48689071226220446290c110d2490455891e115521a6c1d0934d014e11f405a84dd2cb507fe0fe8ab90e822af4573805d158216b40ff824904462b6498282d5816a15acbb3424980ba0e1c56042238bca017456087750eae0bfc3988add09f61c248d5924115625a64b1e8aa883ff2b9c398868900ba2b0455e82ff0d72251457b825d159e2aa41c6918083fb2af4573805d158207f4399838b05fe4af20fec9450d1e1a443448ac515522b842d6891480bb07f455c81ff2e9a2b9c0bd8945002e35d45628269073a2b7402e869b2e0e495c0c6873307223abc79e8fc901ea52dc08b8a6283ff07f455c8aa9157a465405a838f15ce261c4868847093a445c57041fd928a07f449389b3146a2b84bb78399134616540c68d3b269a1d646bb41fd957a0e641818c25164a337c0bb8173128a07f410289c900720fbca9b932483fb0c0cbb78ae715c21cc45548393164a0d0c0bd877d260e440455889072d2a422457488d522a63134a1d8ae2839f066c42a414f829e33cc72c41c38782008a0b4c4990c86149a0a7c05900ae21244f340af8d764f9a011c0231e4e0fc40118f2703e63b6c057814f1fce068c7228ea102263f544c68fc1035a0b3c7ca8337029a322415581851bba559c09387f91006201441488611996088c29485370b7218547ee859922d612fc0e7414f83fa3f940b480231e4e07cc76d81c327ba061c0c28ea11bba052409387ff0fd2053c722809101ce0decaa98c8129f23f7c2338279076a3f6c9fe8bbf19fa09545ea83ef080d053e0118f2703863a840b4814f1fba07cc76d951b1fc2109c66a4169804611d4793414f80463c9c0fe847500463c9c19a8fe500463c9c5418e451d42008c79381f31db60524093837b0ffe3f7c3f4810b087212ecacb9552815f008c79381f31db602bc7f0814f08ea3a841248fe705aa14cc7ee81fd1fca06145418ddd03fe05a216acea100463c9c0578fe103e62b1c76d42499d4202bc7f080231e4e07cc18b41ff80463c9c08581f31db614a42998fdd087212ec17890f9297502be0578fe503fb008c5d841699fbe0dec72240af80463c9c0b281c3015e4ff47ef40af838625140118f2702ca07cc76d80af1f8205a47e681fd02063a841898a1d15723e541958a6b220a435c12491190e32285c31641fd9f9a13742ca81c31bba11cc56293bf243634145738aa9072a0e3455c8a5f158105a601181871e4d02be0e180231e4e02bc56284731bba040c86c40af8b2a008c793816503e63b6c0c28e8b19363a82011c1d302d20b54b2c8fe500463f8475080af1fbe05a46ee80ef03fe07f428a8fdb08e2376a16acea1015e3f7c0b48ddd01de07fc0fe818f1fca11cc6ed40af80463f8416a8ea1088a05a46ee80ef007a070c0ff81fd03a602bc7228055013a0404ad486631fce3f741998edb022614dca3a880b09d602340b38d008667070c01185431fc102be16a81691bba008c7f081c303fa0ccc76d94fb262a046c2508fe70a523f7425695150fe621ac05784e4866705a46ee8ea101de0c4216acea102d2377407781c303fe07f40ec88190fca3f940118fe1088a074c69b819905aa3b6ca7d93151fce138c7228ddb2c6e1e842338ec285ab05a46ee80ef08d105a60118fe1038605a49d7818d1d420b5485993151db60d54ad483331fcd0d560118fe1038605a40c693af05aa42cc98a8edb1d4207f47ef830981ee542a16ac1c31d42008c7f081fd05aa3f7c07b94b70226150c76d42d5838634dc0b4818d1fca)))) (q (q (ReplayFast.packedGroup 6 0x27ba149c6950d6201540a7807300e2016c75e82350c6a1bc4374919b0d7a230479a40c580f601540a7805b018a04e40adccf3046904e68b889190f9e01ec1a18139133a43ac4ba81e1215a284c5928b8a827301ec02a805b18f2053c06381c71295031634a91711236231448e88cf00f601540a7807100ea1cac062815b02720aac14982f50c6a008c156861a82b71ac475e8635052504e603d928b0e9a1a54a0b85f500aa053c02b82930c6a288c3af87650c3612a40ad8f052eba0cdc15c8f890fda417409c886d079d04e640288291e9a04e215cd4c310421e52149c07100b6016403a86f11a3a43a415c82f4818b45c448d88c5123a01ec02a814f00e6016c03a80c50c6a23041b18321046b407c2549014818b01ec87583fb0e561d342f388cf0d6201540a780570ece1d7c3b2861b06864a2c0ad84a91e0a0cdc4c1975d04f201ec02a814f00b2012c02b80c7018a0abc714899b12b63e2436982931bf1088e63c8222822b58dc53c407b822a01ec11a437780e601c4a8b42358efe1f0a03dc115046a01ec2e6817b049f02d45218a0d0a3a279a03dc0b5046a04541d1807b0bae1ec4679816f13ce1cac02c8057069635e41278a01145e5db4516407b8f6233cc03d894b127a016402b89350696093c6bc407b80e601c40ee8059004e009402a805700ea060c10983cb21ee0ddc71f836100b201544c8807b103d0f2e012802700e601c40ee805500ae060c03a934106c635ecb3643a3822a08d42d985d3229e0e165218341816a288493d8a54861b252c49d927b127d0b4e03a807306c2015402b89f505ba59b214bc4ff052d045653c82350f820de408a838501170e7c04585af0eee009c014830d0a8104563e085af022a066c1bc839f00ea01cc045836300525d3410686970eee0164012805500ae0d04b2f87a70d961b8c0e382d304ee1a1422583a31ba21f540228990868316bc1a043a3938a27544d889ad166625521a0c02b00ee0fd439c807311e20d021c2c5ad229e04541b9c1710bb50c861a9834b1351093e02d80551fee12a4724423580aa016c2698a33049e08d402d805500ae29544be8a4302e201742e185ff058f04cc4f34235849e016c02b82350b6a0c845214235846a093c53c919914860b1c510927b01690c863ad94da858f1afc5368451288622c446789170c6a0b1c8fc8a66858f1afc53689170bea4322127c7c3046b022c11182351379022eba685af005200ac03b83a511be022c3cd938e846b279c187807300b6015403a834506b2129a111c05500b6134c51941ed8bc245442ef41e18d620baa0dccf15260a147c2af873d018506de3aa8b7481a34d742249151049e1d74360964709fe0e8c0b0808d036e134c06880d312d106de27f83a302c24d743ae86c12c8e11248a8824f09e2023206cc0210762135a06ac37302de02b42ec8021080e1b143db84df1c421c643a1817101aa02d406c8387179a2d1cb5e8a0d1ff20cf44648bca81b32d841a58a792d7a2f44619833d05fe25bc61640d5816a035487e8bd081ab02d406a91ab122603649bd90951ff2287c50d80e281b3390c9bd40d5816a03545a8851d168d03563958bc924822f345e18ff9178e232427d8bcb22ea58bc5b940ad862e008204fc64b2c4d008620385d903361b1425187790f3a0084233845309de45f492884ed0d322b2478180d504461f040b7809f058e5e5c01b81ed03c2370c1d4871305ba3e5c7f68f7b00a208d402081b71e520c8457e87591fde02b406c41b7837206dc73843219fda3fcc7948afd09c23fbc4449771117a14a42e442dd869637520f0c02122fa176492880d50ef21b142778f030d32088c0b782c7006e3cd48a281e11edd088e01085d925b611d20f0c41b23220c820e8cf0322d603662d68c9c80435c9401084070ef205bc0ff80d92cde1d6c0f08713167a0d2c11181d083c303643ad966f080e07fc2ec802103c20b7486088630be60f1216ed1e1248213920f0c0d909be59bc0ff8021080e078420a935d0dc23b5476841e183c250345b383a71881078657983a7167107461c3838515e6378c59c40d981b2101c0ff82ff02de008405a834b281a07840e88387166907461af83c515e6219485491b081b3101c0ff85d900421b14b4383b11c4203643a1875903a2074c2f982ff0796219c432884f21520ce410b92d505b907fe0b78b0d080e05bc0ff80b5177a0d2c010839306bd074606c81d10112021c2e086e725350d7e1e2916d212907fe0b78bd080430dcc0108b35004211f41b9816f05be0b845e885d929ae1d0c20382ff23c2216442780b506960ce410b96d516c10086203802103fe0084170847d02de0b7c2ec94d70e1659dc20386c5016a2f341a5872b130e243446295c3253a18d45a38bcb01b20b641af860f04e239ca010c47d2a420dcc0b781e100422c320f0c1e117b50086203838705fe176423e94d70e86548416f80b506960084395851d149e2bb442680d92e7a0b4a23ec37302de101c1d884a10976138c23e81e10922147405a4491880e1d5c0cd8b1115d625644ae834b0e56425417282e3092111f627184bb09420ec40b785d9080e128c23e8b1116122bac582874b06961cac84a875b121a213c462933b2b8615ac31a84ff160e158c10d964088fb138c25d84a10762101c23e8bdb16460084576447d89c6) (ReplayFast.packedGroup 6 0x14dc25690f50195011602e816f141a05c402285af004a01e452e8adb13c50116022802514aa46ac490885d0fa201645af885f148628cc8a8915314d90116012802b00b2015402b804500f201f405481151f6e3c2473d8f5f029601a43738fe2822b00942dd8a33184e4ddc0ef89bc81531cec9bb89bc80fb009403dc119016901e603e89f902322a72022c02500b24ddc97a89b512ca131c1d08a5d070e11dc56d96391f52295c15c820b1f05010e3a788e8804b009453e402780b601643708630804b010c054802b00e6009c0128079022a093c0224079aa0a322c8dd404b86c24412021c0a900e601d40948042808b1f0453c404380f61afc015807300b6016402a805700ea1b9c3e0835900862a544fc89cd0096268454e849305f23e3c7668f9d0e5e3424b0a804509f214d43d887ad1f72292a021c02b0dc21b9c3bc807300e201dc021917704d205bc27b8ce503ba46ec0a6404380ea01cc1ac87c100f60d94015807100ee010c27b81ff03ba056c03c89e6808700ac370807300e2010c2d991bb02de07740a6c14d00b9010e03d804303a605bc4f3814f02b724bc4988ab5073624b20a7c07500e60d6403cc05500ae0b4c4de83472cd9010e01584ed00ea01cc1ac87c10dce01ec35f89e700b201544de873305f20e440ad897112a2053c16e821b00f2010c7d0415b9b1e243c41e8a6d22c226420a7c96312e225444b082dd227d053603a807306c2015402b861905a504a61b08b2480f70eb403d40c580b6016406241158eb60a5a06ac17111f902a6015807100ee29f408a8af501aa1afc26f807300ea01dc2bd8655148629b486480a881ab00ac26f80732a0a016c02a889b005613b4b1b84df01aa16cc521834114f10356015811500b6015427686952c6e04a435f86e500461cf406a86c50ef246248bf959d0e2e05340a78c6302b6270c4b6415b80aa015c0ca8138829f0a840cb882e829b1fb429141298d7e0354276805b00aa226c26f807300e2015c09485b303ba04e6687805c82531afc02d805900ae04a47678a7902722f6c0a6893a8273290c186813313c649ec4fa412994b2289c54a8a4724f62a4208ac11500aa053c039807100ea01dc09484df12fa1d6c519921f11e601740638991075a3662094c6bf14da00ac26e805b00ae290c0948a3307fe3c0409c856b237612bc52a85d1058e017209cc05b14861afc536812914660ffc02b8f0100b23ec4038802b00ee13dc3a9877900aa053c26e90670a6204e431a86e5122e117c01188cb0896114415690a90d9a29544c8826502f625b44f39321141904e635f8a6d01521afc8fc90c8825300ac02d805511362954094914f23f504a652180732a0a016c02b8eca818b192c31840a980b6016402b906d1f6a14cc767407b825217dc57c402b805601ec82880a91d6a016c827842500aa053c07680c5111a13a2062c0572a563bf2054c02b00f6016c02a814f20a212a4827402b80f600ac02d80550b66088a015c07b027200ac0549637147102a6015807b01520a4a025ca951342086c4fc402b809629f409c807b005605c44be807500ee1afc5f780c5145a08d451b40c580e6016c02a8c790ba246bc062402b80ea01ec03b86bf17de04e4039802b11e646bc51980c580ba015402d8f55029e015c686819d09523c02015c07b0272056c0158a37145e1cac0628235927a277c039805700ea0d2c09983611dd903161d789df2eda2802015c07b0272056c015918d018a0ebc12740c58c6a1afc0628bd71521031635f8635018a24d44f188ad13dd031602a814f00e6016c03a83610189056e02a814f00e6016c03a8a49145a0d844f080c5869608d2015c02b149228b45ed8a3b0e561134062402b805628820a6c13313b500ae012802b08ca295435c86bf0ef249ec93c920f146e2a4437b873111621ab44ad8cf7150904e6025807b00b601547c3914f2d3e112c22e81150272174c1c24139a29e2a845158a610e5603162cb930314e1012e03d804b2c6e29e48a7805500b6126c31a969f08ba58dc35d80c526e61d14395891b118a1d9c09c8a191c2e45a209cc34312321f3c89b909506a60e1c4da8b251409031652d8a29226e46943d187431525012e03d9637009502a603d9636809701ec02a814f00b2015c5199171123a246c48c88c5018a056c09c804b015212a47828fb3066e27e2054c05b00b2015c67f89f880971d143e788c70d621dc403d8055029e016c02c805700ea01dc054814d0c6a19543b286b7124a09ec25484311b223ec467f823913d6248c344804a84f7016c02c805720ca3c147d9853316950536358877100b6016402b8d190c6229a454085e50d1220240258f05192a3eca025c055029e016c02c804b00ae03b425484a51e023ec467f835d029a0abc99840a98e56233c3b8807b00aa053c02d80590096015c03a80770c2a0fec94586551d9e05341d1892906420f2c83280ed094a320c3ec87e70fe6209c054827b220102a603d8055029e016c83280ed00b23ec437885e7005209e48758455132a28940639397015237da13dc05b00b200a403a8f1f041e2cbcb19827b14490f2e25486171f650c86190875e874718dc47a8321895241d209cc07b02b604e454e40c580f60314149ca9d0526056e02d805502b6053a149c34b13f1031603d9417018a2a4439582930696)) (q (ReplayFast.packedGroup 6 0x2f445e380d9069e0e963958b2d00b90d3e1a783fb22e62f421a7cbc30f7659bc1fd8bd1074a00541a743fb816a1dfc233872b178659bc3dd84df1ff22f1c02e8bc107eb49f448388ab21450d761ae8bd10b461e1a1aec5010b4605c43bc835d0e824fdc306811f00ba02d45cd83f50b9a2f0c2bd813302ce3e344d28eec87eb168c28087410c1a4fdc93f81971b3e07b418282050eb60ed4198435d86ba05c402e435d86ba1dfc05a8b730e562e6cb5e9095121a211c42788c507db2d94baa84351a810d7605a8b7306ba2e6a1a4c6ad2c6609741a443e38e5650b496b43cb907e4dca1d1c3b91ea102a61338ef080631b04208402d806200b405980a8873f3a9486b826505423154612439b99fa4ff21c2c1011801077e0ef828e86ef0bec1c58c9128850a161c68261050901a635e95ff06061d04137877d0d3635ac176934d11ae4a0403480752a0e1c9c66e82d686bb0e449b8924521290d665dc8ae486831ccc347892a844b1adc32782252659034620a80d0867b19ec33a810113f5088e0b08222804b00941fe41fd804a07f205bc025016d005e012801686670094567432d804a348a0bfc02502fd0c9e012878c864300945e7429d804a0a72186c0251c0d0b7601286528127009404942d3804a127a163c0251fad0ae60128f76855f009473c4297804a3622149c0251a5909ee0128dd8849f00946234235804a249a0c0c025030108c60128510844700944cf420d804a245201dc025007504f6012813c841700941f141ff804a1e4a0f6c02508c5078601287d283bf009450741cf804a0cf20cbc0251411056e0128a02829f00944ff414d804a27f2094c02526dd045601289c0819700944fb40c5804a27c2054c02513d9023601289e881170094589407d804a142a00ec025003901e601287ae80ef00944ee4075804a275a039c02513a501c601288ea80d300944e84059804a272a02bc025139100e6012803880ab00940464045804a011402a87b10f5625fc4f4934080ab0c0c3bc8055152e1ae402a85670d324d143bc8b2516de27ec928914512fe0c0c3a080572bda105c31994090732524202bc69912fe2dbc86c931100ae009418189e90a0a1a144e581ef064e234202bc025076a27a42438e9a80ab16b43ad8a3f1b5a54dc59240458732015401286b906061d0434c87790dd61bbc2238045282a1d6c4ee89ab0aa21a1462b8cd90916142459d89d71aaa1cdc02b8aa7065a18cc883405784b64c040cc4045804a1ae492586990dd61bbc2238779008a45bc90f91b31216514c38b8f491676297ca7683ed030200e40be8f6a808b1ae434c86eb0dde111c1818741075e011486d805714be38bca764057876a4412022c717231216340224055804a1ae4181967f1422571cb079104808b1a643bc85dd1c6e32145bd83990ef22b24139823114a210f435c8b7124961a640228759199e0634482404586061d043bc926d013e3512021c6b90d0900ae2d6930c805341ec72e906a804f1d14aef4025804a1e7401580730052010c2ca802700aa015c02284ed00b228340bd816f06060e649fe85e12d6e016c8bb938f0dc247e202dd0431ec901660158043004e165402a8057008a016403880750dca016c17a806916f62832034c595005600a403a847f26721e6c61283991419016e02180270b2a015402b804500e601c41d080bd033207740b78a0c80b3010c013859500aa015c34c804480af01dc0154055937a009c5069195004e010c0228055141a02f4015802904d20e748bb93950dca0fcc3cb40558086009c022914f004a1e7401580730052015402b8075041a01640bd816f27fa1784b5b869f00b625e4544894d03ea38c202dc73307224404483908900ba3c1c5194059804e2832022c87b1c2d009e0128059004e01144de9377235624848a98a6d0f3a016c0148069018a2a9483184770f3e2912034c26505da1af492f4045804e010c2ca86a4804f016402291ab124201a4b1b802522a600a403a820d0f3a00ac01386e1138a2a444b891332bd22a3202cc0430b2a00ac02c806900ef1cec36d81de80d30094021805b00aa29e41e985b312da07841758a330d524a3c26d84531c2d016602c8043004a0f4c23b85b30b2a131c0348e172162299a02cc3a10086165426380250f3a01640348e172d1e2a92034c02b00e201dc891928f09ed0166021837707421654263802b00e601dc0cc80bd27ce385c859950527ed01169bb92f512a9010e02c816f02e200940218a5500f22832021c05902e20094021804500b200ac03880770baa1ce427b808b25c5016603480450b6600943ce807300e2016403a807700fa366449f81ed128e469448c9169229225342c1839f0e72113c971893a80fb16cc012817b12720f4c4a6807d235624849b9894a80fb4ddc97a89312dea24b2034c07300e2066c0ee819b008a00943ce805500ae01a42c4817b076e5a4a034c19b008a01cc038807500ee3664034807500e2066c02b807300aa01dc5a7877d004a1e7401585e1096e317447f4069833616cc012879d00b207b452a8a6d0e9a4c9c9188a79089e16c45104045808a01a403e40439486010c52a407d80ae01546878e13004a1e742d787c280d3073c022c07300e201140e9818900d206bc0ee406980b6015402b83331d66414c77b904b1cc6024407381130292) (q (ReplayFast.packedGroup 6 0x2a8a026c03d0bd217941f280c91abe111407c8cd702ca042c02a8233193e10bc211804d1ad235744158321212e208c69c81fb19e903e60648d5f01f2022e000808b197903e664f80c91abe11140008cbd01f234e40b38c9a81f3327c01e8001197a17a42f283e5079e4f2464c842f1aba0cdc2948d69221a342a064c03d0bd21794695408b833a067c63d95a91acd01ce6248243046e091411e8d391a1635a467a95cb03c6181c312832300ae1c9a037c001197a013c231819d18f6354c61e8d2101ea01bc11b8245047a342c6b48cf503c60b3c959404d800232f42f3842d085610bc2118d631abe35a46ae8165021611ac19090971a1634e47868cf4807b21cc4018001197a557c64f400183e600f40e08d67037a31ec0008d59009a358c2168cd708c611dc43788190d1901360b08ca7000235642f485e70bca14a42a68d5d0846536201ec03d0a86358a01ec0011ab2118c216847710de22842b8852922c900060268c9f007e00f469080011abe03e423181f32542150c8b28cd71a72358c29482430862030445388a5104e22fc148919303f611f46ae805119ea35a468581e32a7501360df8d5280030afc0008d631892013428c811e809b327c0268d5d007a348407a80011ac6118c0cd81d9102e21d40b085e90bce52dc088814329f606f42948d6718f612b4204404d8002358c0b0843f27d1000601e8d2103e6335c084800123fa057c0644001800235a421a803d1a4209140cd807303e6335c07a843f020a35741e8808b027601540808c7b009a12aa045c4632a8e31ec0269540800307cc66b803d1a42312404580011a16032c6ae8109020a090c11e8d3919ea057c0f1897b0c4a2dfc6254109807e327a082c05301ea118c2f485e70f9621d4202852f1ace07346a940cb87a2187c30180ca800308dc000408b833600f469081f319ae03d42318c4900da109c6ae83d10c3e180c0658d0b011620a490440cbaa76189c0f492630d09022e2f585e7011501ce01e8d2103e6335c03980cb1ad2096c064408b843e0ab404540cb846610d40008d0b049a03261e18d388003066c07a84630002022e63d81c91aa5000602885eb0bce0ab410f8829105a1f2c3f98001019101ce04391fc807b01cc01e8d851ac500f601e808b1a721b9438d8d6880e700f40458d39087e032c0398d62819704340b082230196353411982511ad2342c0ae8cf48117095c24340738a5201cc0608435011635a2060c4630ae1022e1a18c9f007a31242f585e5084e357404593cf19e9022e1e8861f0c12539423f828a80e700f445388bf08fa1b946b4403d842234e401e80730a52357c6b184311ac6118c2b888a7117e11f46b486e31ad9002601f85712402228445280090ff6464c1a8812c80e7046c0458c7b009a327c01f807319ae357c01e8d63086203dc1088d3908c6051c0cd961d08c63124ad187db1ad208fc11c8cf50582342a045c08b18b602540608d52811701cc6af808b18f606f48b2408b99ae327c08d8147033631fc25184a92586357201ec07319ae084469c8d5f08c617ac2f48161088204246b482591b56022c63d8105009a316c01e8091036a050c088801b193d06d62f485290a9215346b38d5d1a5e1fdcaa7410982c203dc23185eb0bd2091c219810919ea094402a8c4f020a31ec62d804d007a4f3404884750f8a04440a14109848e010423a8d8480e7084469c81091ac611041058073049635a471182511a1633d40ae9315036a354a0aec0410bce17942328475043a21f2084c10902ba084469c8d5f08c617ac2f38431049e353402a8d0b0466096412880511ad233d423e804111a6236445f806f10521b0c076821f18b631ec15580950366036a127c43102ba17a42f38443086e35a46ae847d11a621d420295ad0a52549c6b3421182be095c248824f008e33846b484411aba084415fc1f319ad084664f8d5f01ee095c023842102be17a42f3821118b60afc63d84a920bd0afe2f58095093e0514a4c8529057e20cc685449f9ac6357c07b819b039612146b342119abe057c1088c7b037a4a82108c4a9042231fa248c10518b603fc63d810919ae057c6af8c9f0ea2359c8cd8c490e8207043f5448b8336478a243c43f021a011a0fdc5eb0bca0c540fd447d8bce17943b18247086a191a23bc5e90bca0f92125c24b00e511d62a68d5d00a6118c23284292a8511962f485e70a5215346ae84290809118e2318cd702a2327a231c1f3197a052464f441989fe158c2b4857708310216b21811b010a10621e5c3cb130d081e1038054835719ac09985c307fe06aa066cf0722364d9a008c7ff0022033222fc4510b7a204438186f70dfa1c147b1417f8d8a2dc20bec17d02fd112e23d920088930e44bae92a32129111e17682652e11106e08b85848037006ca4d44118b72510a1fac657262a3c52185c50506161c9a1aec5bf00b90d3e1ae834f0f822f421aec77908222f0cb37875b00ba0fd45cd80b50e5613fc1ae8bc714e22434423884f118a570c99d84350ad635042b18b73025e2a5c17b899687eb10445e1966f00ba1dfc23385d30b9a2f045e38ff9016a1cac1fa44178a0e05e40124411816a0d745e383a524f616d406c8bc087fb5bb45e343fb8266265c383867e869f0d3cb1b8bd0869f1dfc1ae8bc7016a0fec5e88bc10e565bb41a743fb816a) (ReplayFast.packedGroup 6 0x23e3728d2880e73fd47a080611d620024779804f048e0244039903b0852023a048cff51d620024779804f085e091c039407fa08e0024779807f207a14dc048407fab9a3ac40048ef31e82067ca8580e900fd02468238eb100123bccae68f41033e3262047c2f12079017e70782cf00be008a030c0f701d240fc72f84c100c1022e178903a80ff397c25f8060801342dc0f98009208e0174b5d9039187a145a030cd7101ea03bc0748fcd1be2397c03f94850906123c15d405f846e3eb2009d1671f9900260f9800917c2025481e80091e82023c7fa815729f6410404580610996072ca5a9077275e40ec81f8df10122017c0094061812a40f4a7d904101163d04047806101210256a7d9041084e3d040298009011e2f84048ceb120823d0401f8ff507863f340ac81211fea08e411f8fad1f0a078c8899038801302442a48559207a3d040478ff51d6241042138f4102b214a400440918a9241042ac903d084e3d04294808f09164a82047c0f701de03a481f8df128d6397a045c43100aa4f4c81f407f812a03ec04580db01be0f240cd84c1207a411c03f81b31d623bcc29b8c9880ff01fc20580fb012a022c06f83c9207a036c0cd80231e8203d4260904709865d04047904118c233a2047c4270909022e205869b081609946b884b91c6603ecb95407f881635c4146829909720bb4a4240739e823fd40ab803f0fae1fec3e5880502c23bcc08984991de63d047fa81571a520d1481c8135187a39fa037c18920890156213842d207a0f4481d404d82ce15ea01ec03710ad00be12280f50255006e27f81b88003013401e808b19ae04140178d63193e013401e808b19ae042c02a806f000232f40898109009e118c2f585e90bce557c00d87f9011e024443a8c7b0cc6030406e4055833600f60008cbd193e044c0178d6300de01fc4038001197a2e5c64f402f809a01cc02a802f18f6026c01e8d59091242aa039c055005e559c63d4055809a00bc63d8101015e35740008cbd193e00f46ac843f0bd617a42f384a30982359c29b840910fa21fc418880f11f6317c0cd8cd71d06354c0b282ab059e0154b3e8d0a805f02bc6ae809b18b6000465e8c9f02260424026803d1ab2013c2f585e90bce039c04887cd0f8e20c443b802f094603e420481110806022c0998d6900da335c1108165021641e4685402f8bd217ac0008cbd193e044c084804f0136316c04887c7100e1fc43e280af1aba013423180b3019223eca51898107f20aac33682330432342c1149409005e33d4039823f1a420c9c69c40c9809a000465e8109193e044c04d8c5b009e17a42f580910f921f9c0458cd719f653da059c5e90bd6000465e8c9f02260424027809b18b602443e3887701ce02bc6ae804d0bce03e4204808b0a52573466b40af8136316c0008cbd193e044c084804d007a356402785eb0bd20f44a798d67015e543429480b318f602440d191da8167032401e8d5907a2026c62d804d29e6359c057950d0a5204049d684670166066c67640c98136316c026803d1ab20f44a798d67015e312407280f101ce4eb46908c7b08fe52e454c40b3800232f423181370322559c66b40af800232f464f81130212013402784a3097e31ec0738091034603e204dc001197a327c089803d1ab2013421f84631892123408380fd0a52319405784a302a602cc34d812701361fe46b488750222357406180c92cbd04462f485e70852100a07ec04d020e00f46ac848d000232f464f8113087e118c62485e90bce319405784a302a602cc0938c9901361fe4045887519ae10240b282091ab9026e026803d1ab2556c13c8107193e000465e8c49013633d407e88250ffe126418a8d3902ce07fa07ecc9f0bd6179422a93ef1a16271c69c406f8a5201ba064c107091a0f44961958b097a12d4147809880df013401e8d59000232f429885331ace0bc46ae404d8212357c0268cd701ee000465e806f2a16327a037cd6d000232f40268cd7033e359c07e8d650b12354c0cd80c91abe17a42f387b11886177c25184cb0a523574212840910fe01ba07ec0fd009a596207ec0c9013a357c0268cd701ee000465e804f01f6327c07e819b033e036c6a98d67059e0b0ca5f8d0b1a42357411b8425185503f66af804d19ae327c00083091979032664f8001197a044c0268cd718f606747608d5e8183128c2048d5c809b04140268d63007a356428a8d65000232f464f811302ca11046af804f08c617ac2f380f306f6049c63d87f901fa06b44148055055608cc10f87dd1a1610cc83c8d68809b000465e804d0226327a026c04d19ae04246af8431000232f402785eb0bd2032408d8c7b0182227c08887c48237357c0268cd7193e118c0c2956718b6128c08d81891ac9046e079843107cd03260268cd71abe032463d81891aca118c64f837b020903260008cbd0a6203246b34111812204160c28c5a81f317ac2f48f3e809b357c2188001197a03dc64f804d1ace14c40cf8104809b00fc07c8c5b009a0004a858cbc820b00047858cbc809b000465e819b033a01bc63d887f275e01342658d5c81f3000465e811301f2067463d80c9240103e60008cbd022600fc02784630bd617a40ec8817100a1f1447d809118f6032601e8d59000232f42948533296a3572026c5e90bce14cc202403d809a358c2f285e9007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c03b8d29061e024c004802307823a64716942f1d8e12643ff87e9010606346e6408381d62cfa03bc77d24ca04045b580ae80e70414038c07101a61eb488782750d06514c5dc87ab0db61b84181967f0eb21c5c0228069020605bc03980772b3a45ac992407799fa01dc01c809d009501de7ac84f7010601dc61240d382de0c0c03886b9008a040c882914501a628d46b594f51d91034e0388303220a2dbc612967f0eb21c5c0348f3501a61ed4a9e910f28a61a0c13a93810fda0f7407f40d380e20c0c882914516de59fc74180690eb21ae4022810309ee42741819105184a094c0b98ec9080200f41028038811b0c0c32d4071860659fc35c804500d2040c3a0877d0e4e03f40468503221e0ebc08e80751d06034c8c480f900862a6427380710312147a07cc4b7137101c63be874106061c9c0468103008a03f4038910f075e01a408e86b900ea59fc74180d301f20b7c6948b6f228a140c8c49539219605dc02b9103197e309410286cd0c6632b408380b502120b845aa863716a5042659786371641041e08382e1016a04245598aad074a2aba084cb6116b62d645a687311659041e59780b50c6e2cc207cc3032cfe1df43a08727011a443c1d78e8300d2047408180450d7201d407e80d3184a03e401140d39ec21d043938503061e1b9c37087b118ba26e425a8cdf220a334c9808cd100ba31a40698cc1172a17e412284351a7d03f62c6850d2312060436d8591008501a6181874101da01a203ac3030e8235ac03a82012bdd01a603480fc813b0ac4129910480fb0c0c08680fb21ed01de01e933880d30414034809d06fa0c0c3a0807704ea09cc03e826f04d205f452f813b0eba1a0c040874102c6524479a93810fda26141ee85572d810276181874100d201dc3ae827504e601f413782690d0604140408a5f02c6524479a93810fda05ec0b98039130a0f742ab96b700b501a60b780690776443a034c303020a021c081877d2042309403481070d7a0204044910502c6057c04e82d7153218441768561299a240c0cc409dab5202743318560820f1af48a8829519da1b9416b4069a21e1d043be82bd03c6435cb89875d041e048c034410586f21f0a081c303220a059c07e40ff82e600e207ec303220a3094129836081f7095c53a40f9821a507201fc04f007e049207bc5ad0d320fcc8fc88e50e6e1b8422c805681e7500c95540ed89fe26aa074d21127260b0c34d8ade81cf09c45d582d105b103965b480c7180d0386891905881bf0614134970681b707cc0cc40d39bfe32ec6fe819f0ce10346a9b832a80871de402140cb8d360a9a002c17502f658c400240c986c6466c12982a081830ea43898008816718ccaec862e815f038435d89fa81371dec20b4095825e19e2048c3870a35023e074831080c302f4030405f860e017a02ac4cf00a9022e396912a805b0e8401640378efe5af2018c037006101fe0b28ad480e71a0419e40718efa0c2a037c0d1284d01b61338c0480cf1dd48a340658ef23022030c5ad05a5017e2d682c680ab03fc62840138c160852004c0091de63ac40a4811300e6410400980551e820184823911129d6067c192405580e641040048ef300aa4444299903d00ca397c0dd954500bd0196039904100123bcc02a8533207a4444294801300ce0194758814901da03ac81f8fcd087254f403886e50c2a4f5482496fb0c91017e0098d711be203cc078903f19423f32009c01300ab01cc82080091de63ac408981491ae248040938c99086210b421a842700aa1fe40cd903f2076412481e8603100a187c66580cb1f5a0cdc81c8ff5070a0c8473f401380e641040048ef31d62044c0a4804f0a524444299903d024e1ffc00994e12966022c81f401380123bcc75881130292049c40188a900e64104299903d222214a46b8806d0aea017c7a0807f2792004c7fa96fb048608e421e8fcd1f5a43e411582b70d9d004e0cd823300de4124122801280df058c0048ef31d62044c0a48321087a40fc633812900dd01fe119834d26023fd202fc0091de63ac408994b703a601cc82080091de614cc81e9111033639fc265903900be4a4a039ceb100123bcc039903f00fe023c7a081af2071023e0cd830880ff01fc82380091de6023c7a0819f00b9023ea8d807f00125a8c02e407f80e640fc0048ef31d62044c0a4807f011e06b40c2806f9cbe37c41bd806e811f01fc039903f00123bcc7588113029200fc7a0808f033639fcacf92930046132c093903d0ffe0a4411b823d1f5a50247c2408f80e640fc7a080f7012901fe04880b3015e01cc81f81c5011e01fc069805f2071023e04880af011e026a059c0af001239fc81c81c700b902be047952f1cbe06c475880091de63c94a50802302060b9c6618df081373d0404ac00921863bca048c08f00e640fc0048ef31d62044c0a4804f0fba1084212842b207a40ec2a294b510f239fca5b8f40811f01cc81f80f71e8201cc81f80e501da52840dd8e5e80ff00247798f41207239fc61e802329be0b3c7d68237033e411ca5f903d2b4e128c07b8eb1029200fc894407380fe01cc29480091de63ac4a898c9880ff01cc2948eb100123bcc64c8f4100123bcc73f819f2b52411a039c07f00e6042c6e54073876a3ac4ad480091cfe3bcc9e484451fea34a40478337021a41247d680731a99) (ReplayFast.packedGroup 6 0x606009849282fb004c92d4161802649620aec0130f85056e0098c2c82af004c5f64153802630820a4c01314ed050e0098a728277004c5d6413980262e3209bc013186504d60098c3a825b004c5e8412b8026304a094c0131889049e0098be2824b004c5fd412380262d82090c0130751047e0098b98823b004c59a40bf8ef6323c56b80be8223004cb55410f812a15845ed410b848e08ec41c40db910e4cd205dc74100ae1492038c6bd0d3209bc11885f116d62bdc06d86e9092a1bbc87580bb021601c49de837502b606140f7803328220b74328811081b71a6435e826f15ee1df464e8467021e04741d583ad070a1784b5b837501b6047c5df8dfb1d023c3c75b80092056554c9bc8a86823f0aac6fd8e811a1e3ce208ec26f0d7a1df408784f30d322bdc1188c9d08ce4a5c0b7877d05563dac3d0916f2d6e061c6fd8e81126e3ce2088cc9d08ce147c2bc8c972a1a04446018f0f20d638ac830411186e6178a060c0130181042e35e869904620eb403840fd81fa042c6eb827d1b9d042e14182811ee903f67c08fc304fe37ba009c5af016a004cbb78787232a4682069c81f2c26034c1e18fc281d303f45de40ab82c2312a04dc7c30eb65ba2047c5cd013501e63a08079177101f62e884d880275c94009819b0e5e02ac3a2835300fa0bec1c185a528321984422886306360f1408b8d6080fb5d34047919500fa02aa047d195011e02ac085902701d20e3c39c8b9b20e6235434e91d6821702ac8438b4706a6023c009819b02162e6cae982f90a5204f45e686ab22a6457448d8c99108e0922085c38f01560d4c3a2872f17360be498f88d50216246c17482e7108e213c4628249132e3314bae40e98156421c5a38353011e004c5e396d1179a044409e857301d22e6a088c0ab011e2f1c5cd96b301d30e3c2d5849c81574654849408f82e2004e08e85010b421ce41bc97250a42062c0c3817b0afa0174187877f06a6048408894fb06b6341c0098ee71d763704743859b03ae22dc45c87fd0fd2049c00780ab08ce11cc7718fa3076e59a2009c72f2e4a04740bd87390b4214041bc85210ad60c3c0c383530242047c08894fb00ba0d6c683818b1cda163c292974d02f215f43bf80131b723a9c677859b055222e41518ea30fd211cc58a8f991779004e3bf87772abe1fe43ff8803100a2184665859b0a523ccc2f182db1b5a023c7298ffb099e130426592a501d20b3c009901920223ef46388290823f4c7c84941118a02168439c860d0a4215f43bf8777210204443c7811f1cce40947548ee90b6e166a090c17502f601742d9835b076e47c4082411da32a0de4b1b87912e4a1ce408e8c2303522f1a08ed72506f20e0408e812117a60bec1b48f9310b207c446291330f4e18d461a87472eb9048608e835306f20e0402e874506ba49dc958908b0216282c503891b1232075c0ea88c522925d748488635048a10d42ae91f9177a113ca21411d86f20e0402e811d0e8a49dc9588bcb1236211cba68b0d093a2e6a08ed725185e2f4caf4975a823735ecb3541118b523042075c77301d5021e6509273010e0aa2086c46f1bd24012085d1c70f4504263a484fb2c561042083c1950a41041676f8f2b033e3ff2081c1cf174d000e1c3872b05fe0d2c3a5851d2ece293c426886511f20cec1e383c52b8603d41228435000504067f987b11fd503fe1a783b281fb0d3c5a3409b8eb657cc04d40fb860a080461240eb85fe03aa07cc933109a347a075c4fb0cce104427d971c81cf0e1c2dc8d93120e534c32f865d21e5034e1a18381077e207a046c399011902963639130812b02547728ee90a5e3b8204ed33b1202262204bc1672a69024e0418b36810f1af40734083816a01f65818119161901de5a38dbf16c501d63648b3a80e3062c1bf4069a5b202f4417404b8d961b54342403380520c0c3a080690de2020c02580870066309403893050a3e024c022825480e300a40348e03221e01d403b804b010600a40348e0306063094043803301121bc43be8cdb20b6095496d85fb00e101de0148083009602240348e03016a16541818c25010e00cc88786f1269e1df42d98e850b1201744df8cdb20b609542fd932509f2002403e8581116a1f4440a891100ee070c0d2407798a6261cab68076806700a4378909f146a1a6cb0395930cde4a0435b87ed012e1954019843d052d012e181802900d21bc45458303009500fe0a4803e81070c0c882802900d21bc4545953680fb2c9c1c98c2080ef0e4c609407582de26fa034c303220a03ec014874100d21ae4b3f8361228a571c51a869b00ea1ba486d865480d30c0c88280fb00d22ee4aff95c706c101c60498789264901a61818c25220a00a43a0877d06fa30f4197806900ee01c42a88e85260a1624a1e8f311592135424d807d08b65394764407d8efa1d041818551227501c61818071220901de18180fb060654dc882406986fa0c0c882806900e305bc1978c3d027101a67428eb880530c0c3be810300d201c4039816f011a01dc36f810d01f6328403e8cf1220a0d0ca1780a5061e024c649858b0902343c6268bb31d6e1e24992880d1d2e12d40144077811a05bc039807100d2040c03b8d29285e0c3c63480930012008c0c683c1195a3d7474c8ec71b9a091421a804f01e2331a03bc073011a05bc03880690206)) (q (ReplayFast.packedGroup 6 0xe4c58b40db81b635ec0c980370722036c5c5872b00b6034405c808b0352053437f870709f60724227927d121a241c42788c511561da42c1856b0b662db4b6f8b8083930e440688b78829b0e445c5872b01a205320d4c39101b6016c5c241938722036c5c5805b01a213e45c2872b029b298c5bc40db806e022c11a897e81a300dc0688045006e0344019c3030702057432d803281a300dc00b819081732de42cb8b8481530bcc8ee405b82f600de1c380370e823a340e780a900b614042d1860d1b3e2f2c5cd85b327ee15ac398931f0169024e3a0860d228a32a202dc387178e02a41c380d10b5a2ef485e80930f12165401b8e8d039e036c02d85b317822f2c05a806f135e2f3202dce8d0d3602a41c385ad177a00dc0e78093070244dc8d29351179a2d1c2068265269a0bb411280b9032605747dd805b09ee56142ea833481b70e1c06885ad177a02a4ae991370a5a1e8a068c09302ba036c1c380a901a2574c01b80931d1a073c3a083811b4241fc2ed8317019e2ef40fc91370a4a18349a894f50391036e1c380a901a2574c74681a917865a2c3a784fb21422f02068c387006e024c74680a90e820e0427f93050c1a15ac2bc815d0572008c1de80db0f02034206dd02928c254da068c0b503523a24b45968f2d7d02a6049838717a5024e1c98387161a024c02e80d10eb61a6c35c8779006e0e1c1c081cf152e02a45e58b9b05ee0c145de80e90e620d3c05a97a107663e345e395210f7e25bc2278a71178216cc5e6890f0d6a031c06d906281a31ae40498779006e0e1c1c0814d177a02d402e8bc30e562cb45e393f70b464c3c6d683b502ea06640ef80d083f3140c282867700ad053634d86b901261de401b8381015302f42d680a9261a234479293ff2c69024e1c38093177a1a6435c8779006e1d041c98381161a02f42d680a90a4a23441f5865b16760532054c0bd01522cec02b4093870e024c0fc80b508ce00dc3a08393070e2c340e782091786175c0ff4209870e00dc1c98b0d039e2f2c2f2872b14e2243446289070e820e043b784fb0e921f8417b816d083a03ec02b90db179907fe68d80c324a907e61c3856b012602d43958a71121a231499d8b9a812705c45e34077816a01dc0d88093173625245d741ef8ba654843bc834f177a13b456482cd1e850766045934483571cf40fc417f80ae0ca2083c57f1e8904161838305029a0f4413d408b83fe05fc045856b020a1c640d59363020e1eac0bd81ef164a35ec0ec80b50e5608242dc8ffc84132d649838b2683df041c3d4871903564d8c045856b0e2e0d6c5b7969526820e6401593250052309479a867504aa1bb2083c71903564d8c0cd808b0ad61d6c38b870b020e07bc1ad8b6f285e5a5435141ef964a35ec7ff4107a7ba041c9808009164a06420d5c19b011615ac08287590eb61c5c38587ad03564f749c48523260245ac5928d7b259906ae3da87ad06ea0eb40cd875b22ca343c6818c3d1cf905fe0ff80b502760d2c0bf81050eb6066c09981ab0f5605ec0a985b91ffa50bc77c41ab9ffe50bc77e417f82761d6409b81050eb61ed43d683ad075e0174091813303562ecc09285b90421022e10481ff016a04143a1808b027604cc1a58989013a227437d8852811704140ff85b9016a1d643a1872b24f602745d48b9d02fe1d94045863503dd05fe08280b503fe16e493d872b013a2e743ac8ba909f61d0c47c88f70f9e224c4c3853916060ffc0bf8b9e84131d64104817b1839082610782090423239c0a9420983fe02d408287430e560844099834b04124cec47b884b067e086c4739697170908464738ba4841f179c0ff80b5020a1d0c107813b174a2e7c39585c307fe26643568ba725821ae45ce868f089a08447208b450966221444188c50f4a1da45818a351af508460828719075a09bcb3f8bf90702243ca69420f842a08441074215820a07fc09980b50e86054c09285c303560ffc4cc81230a7a056c36383ad04de22649608bf9089a049a108c1ff016a0d2c08281330e861cac3b488f71096224c19f899704361c1c29d96950999083e3a18105016a07fc104817b170908261aa909083ff05bc02e41fb826e2d748b18b3083e704ec5d48ba5173e2c0c3488a4d130d07be8fc8ba683d30d6c06941d9a6ca3c520dac399006504163ad8105163e05bc38c81b50f5a4d8a0dac0b50eb62e841a58105163e1d6460783590f660eb45a8821b1ad606d47d2835b16de0e5c86c8032836b4314869864c820b04143ad81b506862c942f641b58eb604ac3ac875b03b22e8c60c8b5705c2097c0da41d98e561d6c0e6d30716a104163ad8719075a59fc1cc816f030e0d6c2f6875b22ca3ffc3d5810500b9072e3a2890d12364b3ca6941c995ae2d1a0d5c21b0d5e06aa0e3c5a32ac9053e2eb875b0ef213fc54b8025029e103c76a84da838b24342a58bcc83870be4b2441b5836a1bec98341c182ba00220b0c161026906fe0bd81ae837b066ca5b81d9161e003c40c830f0fca2bfc0c8403b8d32441401d871f00be1b4459d41bb8aca0a742ee41b98cea19ec6579068836b1abc3aa9602822304445868393025904461c3811081371dbc99440138026026a072c01301c906ce0098f708363004c76c41af80265af20d4c0131ff1069600991fe833b004c33e419580262a6a0c8c0132d71) (q (ReplayFast.packedGroup 6 0x1ec492b81ad01b61b9c5684129806600245d28bdd0e960be484a81010bde243208fc0c9073a35ec1ad80e500663fc203fc16f04d20e7405481dd00fe45ec0ce936281cb0e740c9859502de0174134869b073a02a43be8033008e244c4348d35015e391c08081a1078d03260fe80c9016a05ec072816f02fa4dca072c92110d205bc1ad8d7b01ca047c0ae82ed073a037c694411f80ba09a41ce80a90d361df405783bb182e05ac0c6966b0e221c942a1852081cb0e749a683bb02ba0d62064c1fd0252047c00b835302ca0574072869b073a09a40c4902902c60322072c1fd0252047c1ce815d06a60d6c0b780e505da34a2072c05d04d20e74054869b0efa02bc1dd832d01ca39220b5c1d326ea495a0b2c17b034904fe0df800880b7427c230845d08ae05ec0ae817102d64c3c02d875b0b9a05d408a813f29b610647ec879b1b7504fe0b2813e82d7017422e8199275e163c2a18e0c80c316b405e8d0500c2099c13593bf061a06640b593fe841316b497f4027ae36009c091414f8042033c0a7420189ea389a0ffc64b118107f6019839d038107e61a98847118a0c64380909083df00cc9bf932283d3033c07e402785f61ccc019802683c70ccc57b41d584c200cc17081d503e2244c434890721820db41e282f7153d077e2d68a6483970c7419d41bd811a06d20c1d2932e9505fe395843a82d32e745d285970275057e0a9813b0256057c09c4167806e04720afc73502b5037e1ce80de81c357cc070415980660d7a0a6c033187d052e0199154817302e409c40fd874207e2078c033039503be93881ee81c700cc5c940d38066534a058c7331a8102962dc837681331de436c408585fe038a041c5cd0eb6106460f808480e716b4106400d8e7a0fcc006406b8ba60532032c08b22990156946818280a71d6c6d64051987a5e72027cabb1d31011e019937a807f1af43be840b014a0bbc36e8098806b0154311402f83621cac5e682a52bbe30d2008c083023900362d68ad2801710d4017400783d2002c06980071f86375c69280ef0046003436a815d19f23f440ac93f700223a7c468829f04022ee401681bd00ae00d4a729324802300cc08e811101fa514c0bb808b02fd0036003800d1f8621c48349341022100360699145000e3f0c0118073001a3f4436d80330e82034c008815d007e1eac9fb88d100ca2dbc27b403f9fa65ba438c8b6f0256337c02385311da5004669287410da21b6c0ae8ed70eb650c4561400d8da21b6c06981671f8a23440ae8b6f0af657542e98012800f0c3c00580d3078203d46f78009000e3bbc006803f01fa3e0475681690022126201fc253007e54dc370806a807f094c81884312a6e40ca006c14b009e0f040048def1aae03d43a0830f001a0c8c01f8ead048a0b9c11b8499206e3e9c3ff86250fd21c9c05886e108ce42ec1ea94e4801b37bc07e8f81047a0032003c00b078237bc069805300a203f40788ead01ea0c3c0a88007001903c60af8c25060e501c09f903702da10a421782af205e0f44816405181a6002c1e080530e820c8c02880f1007d014e0af824500a503c6129842116de011a035d037086a40ca029d407206d00fe1e0803e80a3355c0298051205e3e9c2aa81e328ae18ac5e2403f81ea0c3c75681511a7d00361878c6d1d59002e79d80d306b63a4c79080d303be1a6c005934d06c20c3c7908dc901e201ac0af800d1d7e3c6c11b803e83bf37241408033023907563488033050a447c37d8f6710690726341973e838f1a3c01991572f4906de1c68fae832700cc004414d89fe01ba071c75711c1036e325809f2812563a068d683224d020e0a68b16806f00dc02e8b37006603440e083990105034659b8afb02622c0a01bc063006e01740198b1f06262c5c0688b0d008a2bec3998b030e6a07dc59785e72e622cc2068c03709f6039c05a40638eb613fc068897f15f602d4031856b01c6036c58b40e3806e00cc2cb936d121a23145b28b0280c71d6c27f805d01a225fc57d80b506a61ccc29480370066036c58b868f0b2e4db448688c500c62bbc93881d9163a16cca1a86ff0e0e13f43b390912b823bea031c0370b2e00cc9b6890f119e1d6c27f897f15f625ac4b3852901c62c742e980631a362cc41fb81b71605038e2cb803326da244c4348353078e07541af82e505c62434462890f110e1a3c39985bd286a12c437f8fab2121036e02e80d10eb613fc4bf8afb016a0d4c06d85ad0d321ae401b8b0306b61d2c0c981a901c6174c53240e395de1de458e80a11d8a038a0d4d271075a084a0c9c7330066085ca2a922d215e442442640e3963a2bbc050964481b71d6c3bc84df282a45342648b1d15de0d6c95c40d1961a02d427f80d115f61d04581976710822242068c72b00660bec7c992bd03e21a3c78f90af162d00de01b8b2680b70624b8b403782f600dc581896712d62bbc58680e3016900de01980370a0e17343ad81d925062c0c5868b1705fe1a3c0e381ed15f61ccc95e4037816a2c7c0bd8b0d0a3a2c0a019c39101a2016c5bc8033006d016e01b805b0067036c019414d8b2e2c9a02dc68f01b6034402d803707220e045c580b90e5649f44839089171e2e143a29237216a5b149588b8116fa2d040fe805c81b7036c0c8814d01b600dc045805b072625fc27c80b519ce2c9a0a6c0db01a2) (ReplayFast.packedGroup 6 0x1d2417f80eb0266438442688950ec100d6002815c80371d64059400582e2006c2d180050e1609b200dc05d000a006c3da91230f5a1d643ad87190e161404987931505b60ed42d1859324fe1494aea928521d21fb470483311af5006e00d80050eb61c6438585010d72168c9fb860d0a4a014c026910506620e8401e8115040a079457b876c8037006c0df835b1af63faa00dc01b000a05c402e875b0e161de42d183f511ce00d40c38f1505b6362cad3811a806b168c2808de48037001404581710b46239c3ac87190d2a006c0cb81bf06b635ec7f58121031625dc101806c8037001434a808b02e21d6c385877911ce1eac0258d330242006c04380350131012e002869502e201743ad870b0ef2168c1fa88e70d7202841ad8d7b100259aa00dc5a3037e200403c400582f6006c3bc85010e7a1c9c02786950d720014025404f8b460c1465a81148097012c0b885a311ce006c96087790a021cf439386b90f7e46240bc927f032e5d0c05783b303da079c0f5841f06b606fc6bd955d0dc61b840e48cc901ba013c6ef82db1fe23fb4239810e809705c42d188e700361ae4a1885cd2be602bc041401b8d72012c00d85cd0ba2173c02a85a302f6163c02d869903c625cc0df812100f301748b2835b1af6387a02dc6b9003601542c785d100b61a6c0ba8179134e173c3b5877915ae05ec02e85cd009645941d9835b0235016e02580550b46006c0bd85d100ba173c2e6805b033227649d78081028a06fc48f87b10181016e025817b0241015600d85d10b66012c35c80550f7206fc3fa81871af6040202ac1870036012c3d8813e8037012c280912311ce168c0b881bf24fe57cc00d87f50736061c0c280552f0e4c2a02ad3dd0b463c9402d8d5517a9006e0ba85a32be605c4891850100aa47c4985801b2ee5015635c804b0f7e168c93f86830ce605c402e95f3037e05e40bd88e7224615f402a818b024201e46be93a528fa0314070407980ba1ae461e8ced01ba39ac6148d1516de35ec683810d00f23c7475d8f2f1d223cb46b98c7480f301e40cf90251d52003c6f540799d0e37040078ee680ab01740cc93af1c19013e1b881e70242111c1d940358ce600d4044404b809614043a09214809714040f687790e821c9c05c80c3011e0f7c17b897f0d72015434286870d36013c31a804b0f6e487c2e883b30556174402e8167016a03a4130836f10b62164463884f25562e9c5da8c0c809f1ae43bc850103da0154342869b0e821c9c05c80c3011e0c1418788af009e317436e85a302e204549fb81792be60fd402e860d10020ed416d8dad0f62341c03e95b3045a403c03c82d5045e334c6588d111ab5023e2e694290a2a5592027c1790d72460c90f8ca30f6e162402a93f70a0225fc90f86b90f6e17441d987790e821c9c183830500720fa402e9183238602e406188af03da1a1434d830f10020ed416d8dad1a0e01f427b80bf045a00f46c18d11011e013c68c8d3e811f042c7478c7280ab1de428087410e4e02e40618307060a1ae433a80a300720fa402a808f2386561a047c0c90ef214043a08727060e0c14051803907d202e40f6830f11ce168c0b893f7011e57cc02e80ab076a21e416d8dad0f62341c03e84f7045a59ac03c82d51b0632c40dc8d11048e356a02ac7790a021d0439380b9018603241838305014600e41f4897f00aa09dc3f694ed129d015628087790e821c9c18381ed12fe5e3402a93f70b9a36b432a40c981461de428087410e4e0c1c18281ed12fe0c3c35c86332b9222bc7df93b52f1a0b24165805d00aa50c48d985a304da53ec40086e100f254dc16a8e3f19a6341c671966b048634fc2128106817304140518394815f14043ac86b90ef21a5432580db22820fbc0578b3b004902be3259141115e1a54b2f809f0eb206ac47385a314f638cc96187b12e2d02560ae90568113499484f407f8b663134ba286a0801f3f2c2cc800f2a5222da03cccb31d2501460ae8936802f005c1ce80510d36023407d80790369014600b816f04d20e74887802902ba43ac1dd4017816a0324134839d06b635ec0b7805d01161ae434d8043015205cc3be80b901ca005c8c4890b00ca532472c807f09be333486f84c5028e014410590151dda408c299812a80ff017409180c70249005e134839d06b635ec0b7805d0d36010c0bd808b0d7202a400b8173011201fca64819d0ba64d8ca2981770e221c941eb8e97012a4beca50839b03750256b3594e70a4501fe134839d06b635ec0b7805d0d3602a43be81d9015e01fc0919617024901fe3be816f04d20e74054869b03b202bc044835b1af60174021807f1c1204bc2a18095096a346a04ac4d30276048c09c83f7082a0be41f8813680ff05bc134839d015252840c4807e811309a41ce835b1af605bc02e869b008605ec04580a902e61df40a3811f03b202bc70494a103ba037c04486e70dc602545688185243a502406540958c52420c04a84a702ad047e3be819d0bba514c0f040e5873a064c0648269073a0d6c6bd816f0d3602a40b9877d01ca0764057803300ba040472381a103463ca497d8edc81cb03241ce835b1af616cc0198100817305ec0a980c904d20e741ad8d7b02de017434d804302f602a400b80e5023e02e4019800902523ca4a5081dd00fe45ec28f808902ee4d8cb3f8e9729ea)))) (q (q (ReplayFast.packedGroup 6 0x1a45e5815912de0b7c5e6802d082500565cd8075014e2d12009cba1025600345c0872b148228f403c834b1786005cb4a81cd163d003600680130e5e0c3c00a8bc3002e064458f8d8f009a243460686950e7a2eec5d04015801a290451e801300f22e82006c0150026003417d838b0e5e535442c80a7108e213c46280190336000c03a40158026003400a819b2cde000c5a240158e5e004c00683530716017400f874b2ece593c07c8a4f1f22213443288f903ae3e4c91683c50f06570a006c01500261cbc187800d002e06bc5a38b9b01d20bb41328073017a5c245e581f121de491a006c01500762e6c00680e880770c3c0c880130e5e3dfc0b38d8f121a211c42788c500330174009872f07da007a00ac0130e5e001400a8bc7002e3dfc1a9806c802b0054034801900260c3c006801700e606bc5e59577038a491a006c2f9068e1d2c009876f0e5e0c3c0c8800d1e3e1e144868847118a0c6418d975516ca09040aa8435240215c408b88a701361ca4322401997363dfc00f401580261cbc187868f0b2e005400c80171efe06440b3878b04be243c4868a31003e0aac1a3854b03f5006622785970d1e0c3c0d78a0b17362f041a980d30e960be4035890708923bec0ac81ef179a22ac31e863b08360b94b6140158026165c397830f24fa243c4868881108e213c4628015035e2e6c0e1933b1a3e044c2254015802e3dfc0b3805d0b7a236a009c12b02860524397830f0d720d4c09d874b0076048c009805d2d3a04b40d780892afa098cb3d846901a2054423840138076048c00a8069002604ec17c8353024a066c00c812d002e059c00682b502b500ee187801500d2004c09d835b06a60494b37805d003204b400b83ad0352059c00694552e66056a00cc00500fa054c397838326ee0acc42c885d108a213c3e881c31a3e428c2ce955e8027174c009805e802b13fc3ad80150ba601ac09b87470276024c09180ef26ee21645c8884f0ad65b7468f401588ce0c3c1a9813b0e960be41ad8093024659bc00c8167032200541d68065007e06a46f0821728aa0ce47be884f04fe58fa00ac30f2cde059c002812d2bd2056c00a803a803300143bc801700322b5a049c3530eb60c3c049811d002e04b40d794d5051221642a5813681270be40028153089e1dcc18782790d2620ec15a81370356056a046c72b0e9650aa03dc017164a0e6404681a680771cf40764009874208240049751007501862d68741074202f4030809300f6066203ac68f0d121a440348ba700e62c0a01cc7590e7a02aa018c3b12e4100963ac802101b200c401240358e821de427f952109be174c076854707660c1c182840f007201d406b803481671d2c42788c50de902be34d80050ef20bb456b802d1d2e03f4992401b8a06015c113801a815b16b485783f3040a02ea009c779159202b42689251059a004c9d981d080bf02b40ef402b8e820e8400e8d1700c1007627f875b0ef22a5c015805f04020072012c779019e07a401240ab8c962a3c9619562814b2f0c93d8bc681470ff45e1404b809604ea04cc45d0b960b12047d28f024902260968e1b0275021e0b78b4681072d8c5ff8b4481032d1414d8b9a80fb16f40a9407b83b60ae2034c12700f601a45f2407b973a00cc50d8a1f016a1cac1a5874b00f22ef400b8b171b1e4c1c1f1890d02de2d34423884f118a0174b4a95c316f210d49b880b080f31d2c1a5872b00660bfc52780030a3a5d9c426886511f20ce41e395c30476075c63740698f3a057403c805d00d2049c0de8b9d02622de203cc16f00d32e7403d8bbc80b71d04102955c805f00bc5d482ff1799014e0be813480830ba418040358db64b9a00fc06900b600d409d803300ba02d45d2872b003e014c5d0401f827602d4395805b006a01a400f87790eb654842e98a9705ee0c0c5cd804102d214aa034c05b006a04ec00f805d1af605fc5b68ba500d22e740b4868f165a01245d08b9b01de005c5a2806da60e00da034c0330b5a0c5c9538c9d006e2e9c1ef81f51d39016e09d805b02fe35ec1ad801f09be00cc02e80b516da2e8447387491a9e2e942dc84fb009616b49538ba70d12316424b8b9a80b7007c26f813b0066017405a8ba10e5600145d280538b7213ec025804501ce2e6a020c45324a21a645db401f800a2e945cf80b5027600cc00f805d00a616f41598907248e261c0818036803f001402e80530eea0d9405a81af003e054c09c81250292050c9bb82fb06a61cbc2de84511f26216442e90c1118a1f4443181090b0e1bfc31c83c517225d741ab81d7047a5be200fc05306ca06bc05a800500ba05fc5b682fb12660d4c4328883078a0b7c02d806d258a14ac7c981b70cba1a24347859503e2010401b80a500d22d3400f8bd880d301a485784dd16b612c45fa406d97e22d649a981c708da1a248968bdc80b702d4029817f16da0bec9628f93036e1a3c0f88037088e02f45ce4053800a014a02acd7b06b600cc35c801704de084c01b9455130e244c43483cd05be0b649d795671dd5014e09d805d016a2e6c5cf808b002e00dc4c3890f107a4d9c5a281d9075a084c9be85dd16da14a40268ba70d2a06ac39e88b301d9013eabb8bca809b261c4868847121e231c395803306a607d4379935b03f20c7c17e863f2401012e5ce8ba125222e9201ec5b909f6) (ReplayFast.packedGroup 6 0x6bc5c2927716e5000605a8001003e000c000805d001a00140048153170a4dc428e884d178e1f3c00b898702cd0026001835b1af6000402e800d0b7200f4004872b00262dcc0fb8d491a9e067469e401380120034000805d0b7213ec0018d7b002e022c0b3872b00020174006813300061d2435c8987121a213c44b88c5067e0fec9b8853f2b86185c5c4400980020174006803d00060d6c6bd81330a5200143bc8139025a1cbc0fb815f011632e439e86568007000402e800d0a5200143bc87410006054c00f8133007a04b400b808b008a5a544bf830307322c9403d811d0cae01a40918cdf00522dbc28982e107c20bd46a540038002007c395800d000201740018b2d00d201142d6874901d604cc7c68a0700660274004856b0ade15b40b3851f139e1a444c3930707be2f2c48680f30c8218dc0a6884f0081000e0028001174a1cac006834b0a3a2f1c00b969502ce4c1c5ac4001800200343a4800500060054009851d174a2db403a8ba709f6431a009c003002a004c00b80010e561dbc019800d0e9200145b98bc7179630dc27d85e5263a491a001c0190026005c000872b033600cc0068529000a018401280690036000c0518bc0803714a4002801d17490066009801700021cac019800d0a52001400c8061039e006c5d28407003b2e7c2da804a803700040cd803300d2425448788cf00062f345e5924901d1006600980170002066c00a801900062f340278b728033004c00b8001001a1d240028ba516da01d41ed8b9a802b004c000872b001a00140398069002a2e9420396ed173d0056000819b006601cc0349095121a1cf400b869b00062eec5b94013802a05bc0094015802a35ec01080010e5600cc0068529007244044868847003205bc5b98b0d179630dc1b34019802a0004006851d16da0e24581401580420004395876f006600343a485290d7200143bc874102de004c3ac80391e3e440448380150a3a2e945cf8081174e13ec2f287e105ee05b400d8726802b00043958033001a14a4010816f002600e4880890d118a3c7c3ac87410e9200147c68bc7161a2f040518bcb07c6374c27d85b5286a01a42b586350b2a5d8c1ec956280270084000872b0ede003435c800500263e345e38b0d179a1a444c3890f260e2d1c1d88bc108a216d41a440138042000400680050a3a07cc1308b0280030034002815309f600040458759027604b409b85e70026048c06c81250d5a005408e963d22961cbc39680690272056c0b680ac802b004c09180d9024a0ec400087590d365c8400e83a1073d004e000808b025a04ec17f834b0eb204dc006913f051204940888013035d0006006800502a613ec2948015023a0084000802b0e8205bc016812d022200c400c815a806305bc09685290e820b840558137074e04ea015c015023a0004170825f0042049435a800502a611443b9800d02720644143815b035604dc8c3813a8003005408e800d000a054c27d87730e9205bc0968111005604e4090872f06a60bec00087e100ce211431a923906ce07c4ac7815a8057008400685290e8200ac016c5e50bce056c055813680571d0408e816f025a048cabc800d00420494294802b02b603dc0558069026e1ab48a5813a80570474006800502a613ec00cc72d2c7a04ea00ac00d000a054c27d87730e921de400b812d002a049400e874100c2073c1d0806902b603ec2f2868b0e5a05b402b872702760bdc1a580852b62264c10b8018803b005c09c81af000a054c00b812d05f61cbc228800d0b6a1d2427d8668803300c40914015802e04b400681430292066c3a4840701b20d2c0918263002604e40d7872f1c3659ec23480d1048a03d4255401381b2048c00b812d080e0bfc0e7802502b625bc09b400d8d721de400680130eb613fc00a813912fe00640a78034803300540098779001a04e409d874b0eb613fc4bf812d152e0bdc00281530ee604942288019033659bc091834b04c61ad4b70811d0056073c034815b0bca1a2c396896f2e22254c3ef88ef026e23dc42884fd0166072c6e94019802a0494009800d027204ec3a5875b09fe25fc096874100ba0d2c00c802d003a0974130811d0d360e8405482ed0eb61de454b8305060e010c02c80af054215dc2bc8206803b00140a9875b09fe25fc096877902762a5c17b874106de216c42c885d1e46213c3e881370672428c11282170b2a007404f8d8d267900b6002801502a6004c3ad84ff001a04e44bf812d0ef204ec03e84510e962a5c17b865f06de216442e88c50fa2428c2c385950df24e1c9864019800a054c096805d024a1ae43bc812308be1a1c56140158e56004c27f875b0ef200cc00c8987121a241c489884f118a4304434802d152e25fc17b803b0bae59bcbd580151f1a023201dc01f2f561d2c1a5933b2b86282c5038357078a10d41748720805b004c00c8987122621a448688c500661cac00689b7137635ec5b693070e9601e499d95c316822dcc21a966f01de0eb402e80551086075c39083c48033004c0068019136e26ec57d801716e601e45b64019806613fc3ad897f0032007c03180350d3600ac1d08069212a241c860931700d2017435c8779178203a41a780ff018e028472d40198eb61de454b8305060e0bdc27f897f00661cac35c819b2cde0054001834b161a021c34d802b039e)) (q (ReplayFast.packedGroup 5 0x300a006c00102da02d439580330e8a0574078800d018202b4880800f920e422486088d501222e6a006c001118a22ec2d680b50e56057400282ed04ca38cc05b912f0c6a57f483940098002001c60585df076e0252003c0b502de05ec00b8c0b079600da002c00502e200340038009000a003c008817b179900460008c350d6600cc13194211751003e0028009001a003c0bd8001212602d2007c05d0d66003c0088037019a004c0bd8bc113162f0a009c5c5079602d2008c03302f600445e581ff16e604c45cd40118e621a2492395d7120e1d3c8448bc31e0e262c5e0400f8d6e00cc2cf89490d1e00dc0f18068801b00040038009000a2d8c5ae800f168e00445a0800d00ba00540098aee802b00045b182eb0c025afc48c898b12122d42009c1ff16b6263c5a240118002020a007c17b0009001e0028007001e05ec5a3400f8002001c0048b630e9a1aac0198acb02822bbc5a083a10381001e0028171000a05ec008800107720014004803300ba001c94980150b66004c063800f1cb5004e0008bfd07a62f02007c001030e062c0028009006601741dc80072526004c2be815d016a415475a8e691b6a0e8c6fa8151018e003c23c977b17810056000805d002a061c028401580020702009c18f0b120624b8a4007800201740bd970f2166172c04c83b92e2a0634acf8006802300140b8800502f6000400886af001200140098bd3000200cc02e8c150b4e2eba009c00108ba1aec3bd874d01c6168c280807f02f205d41e98bcb0d2a1a140098b73254e0d0403440138b464fdc0e7829300b6025c6e14011800200240198005001a017435085e30022004c0bd83b9206a060c1d08b1d12922f02009c00100ba178c004800502f60ee40c18bc117d61e7c5be40118002003402e85e30d4218540028c1517fa031c1ff801102f60ee2008d04d298e3992006c17100090026002800902f604b2004c365000206ca002c001016a00140d88001000a02d40ae872b006607040048b6317a600341d08b8f26a6255c3448595034a0834617400d8002030459b81d525ad00260008033038202d439580050e8a00240068b472dce2c32006c001000a02d401981c10012046403b40098e8a00cc39583a10012575c3598b47004e2d02004c0330d1e1a2403480731796009c5c34005800202d400b800d006607041cc80050012308c8ad8b58801b000400b80b502ba04d4091811d210e0b8409c802302de5dd40da40098002005c1b280b50e5600cc0e08399000a00245b18b37171e0d4c9834009a6e6456c043835c800b0004019872b1236246446287cf008e4b5c8808011166e2bec5f991f88007) (q (ReplayFast.packedGroup 4 0x1c27f80030b660024395800b06ba0034947806f183a1aac0a580e32d621a3c60d803700e601a2006c00100ba171cb5b817b178204645cf400b8012000c00380b502de05c400580010e5642645f385bb0bfa2f02005c001000a05bc39580330b665b1c09e8069005e1a3c0a540098002000c05a8011000216cc02e80530b8e023a001c001016a1d140ae800326e6246c4908847109e23144348009002e04ec0de8181027206441e283c70e5e070c8488bdf00164daa004c001016a06c4001c0b50066000c0b7800d00d2003c84a4003800202d407888c500660704004815d000a01741e58037002e38cc1d0863517be000a004c0b5000a05c49b989190f9e002401983cb212a00dc5a18068801305ec00081b10169001e00080b5000e002400993731232452400a817b03610056000812b02ba054c2ef8da728861144227812509a201a2009c001000e02d4008c16f03610026000812b0b6606549478160800f02d4019800700d2425448390890012004460593728023002405a8033000e01a484a890721821a3c395874502de0044ae997930cca0daa008c033212a241c860908901220292004c0b50066001c0349095120e42242d1850102e2000403f9372800f000401981c10b5a001c06a818b2c31001e0008007000a002400685b32d8e) (ReplayFast.packedGroup 3 0x80b5000600140b79092800b000400181350066070405a872b02ba01740038005182a00240bd83991846177c5c78da503ee2eba002c001000602d484980010006002c6118529000e04d401981c1073200145c787e300d1002e0bd8009800202d40019092800b00042d68003026a00cc0e080b502ba001400b839900e200dc5c783f3009a30ba003c001000602d400396b702f6424a003c0010b66017400181350066070405a815d251e3134611852909fe01bc61a8747000e01a40d2868f212a0124487890d17a62204423884f118a0e645c7909108f602c45d740078b5a29449258c9d04b220da001c0b50e8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34474 : (runProg 6 (evenMask 217) (s34474,get4 s34474 0) p34474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h31 h32 h48 h64 h74 h77 h78 h91 h96 h106 h112 h120 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7706,(R u1 Z4 1)⟩,⟨Z895,Z4380,Z895,Z895⟩,⟨Z1787,(R Z5740 u124 124),Z1787,Z1787⟩,⟨Z2585,(R Z6890 u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z168 68),Z3675,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,Z4676,Z1090,Z1090⟩,⟨Z1952,(R Z6066 u31 31),Z1952,Z1952⟩,⟨(R u117 Z2750 117),(R Z7035 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3863,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1250 57),(R Z5090 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6394,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2922 57),(R Z7277 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4194 u91 91),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1500,(R (R Z5383 u48 48) u112 112),Z1500,Z1500⟩,⟨(R Z2318 u13 13),Z6614,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3177,(R Z7522 u31 31),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3488,Z7724,(R u65 Z22 65)⟩,⟨Z941,(R (R Z4488 u48 48) u112 112),Z941,Z941⟩,⟨Z1818,(R (R Z5821 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2646,(R Z6937 u31 31),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3726,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1124,(R Z4728 u124 124),Z1124,Z1124⟩,⟨Z1976,(R Z6130 u74 74),Z1976,Z1976⟩,⟨(R u117 Z2786 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3886,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1315,Z5160,Z1315,Z1315⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6453,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2942 121),(R Z7425 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,Z4248,Z714,Z714⟩,⟨(R u78 Z1543 78),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u106 Z2380 106),(R Z6700 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7585,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3547,(R Z7762 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4595 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5866 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6976,Z2681,Z2681⟩⟩,⟨⟨Z281,Z3763,Z281,Z281⟩,⟨Z1162,(R (R Z4972 u48 48) u112 112),Z1162,Z1162⟩,⟨Z2012,Z6202,Z2012,Z2012⟩,⟨(R u117 Z2844 117),Z7197,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z541,(R (R Z4094 u48 48) u112 112),Z541,Z541⟩,⟨(R Z1367 u31 31),(R (R Z5201 u48 48) u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2216,Z6502,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7452 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u77 Z744 77),Z4291,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u32 Z1620 32),(R (R Z5535 u48 48) u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2418,Z6753,Z2418,Z2418⟩,⟨(R u120 Z3292 120),(R Z7642 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3613,(R Z7816 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4648,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z7003 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z332,Z3805,Z332,Z332⟩,⟨(R u32 Z1184 32),(R (R Z5036 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6322,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2902 120),Z7241,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4148,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5296 u48 48) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨Z3068,(R Z7485 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z814 1),(R Z4336 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R (R Z5690 u48 48) u112 112) u124 124),Z1724,Z1724⟩,⟨(R Z2451 u112 112),(R Z6830 u31 31),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3359,(R Z7681 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3425,Z7710,(R u1 Z9 1)⟩,⟨Z903,(R (R Z4394 u48 48) u112 112),Z903,Z903⟩,⟨Z1791,(R (R Z5789 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2602,Z6905,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3689,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z4688,Z1101,Z1101⟩,⟨Z1961,Z6086,Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R (R Z7044 u31 31) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5106,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6407,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7287,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z4210,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1505,(R (R Z5398 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u77 Z2325 77),Z6630,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R Z3182 u64 64),(R Z7556 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7729 u64 64),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z4504 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5838 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩⟩,⟨⟨(R Z249 u14 14),Z3732,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1128,(R (R Z4914 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1984,(R Z6146 u74 74),Z1984,Z1984⟩,⟨Z2806,(R Z7125 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R Z464 u42 42),Z3950,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1329,Z5167,Z1329,Z1329⟩,⟨Z2189,Z6466,Z2189,Z2189⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z4256 u91 91),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨(R Z1548 u96 96),(R (R (R Z5489 u48 48) u91 91) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u78 Z2384 78),(R Z6710 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3242,Z7593,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,(R Z7768 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z4612 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5914,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2691 u56 56),(R Z6983 u31 31),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z302,Z3784,Z302,Z302⟩,⟨Z1166,Z5004,Z1166,Z1166⟩,⟨Z2018,Z6222,Z2018,Z2018⟩,⟨(R u117 Z2848 117),(R Z7206 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4110 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1400 32),Z5233,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2222,Z6521,Z2222,Z2222⟩,⟨(R u57 Z3002 57),(R Z7456 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z748,(R Z4303 u124 124),Z748,Z748⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5564,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2426 u48 48),(R Z6784 u31 31),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3321,Z7648,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3619,(R Z7829 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R Z4653 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z6022,Z1928,Z1928⟩,⟨(R u53 Z2732 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1196 32),(R (R Z5041 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6338,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2906 120),Z7245,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4162 u48 48) u112 112),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R (R Z1470 u13 13) u31 31),Z5312,(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨Z2241,Z6561,Z2241,Z2241⟩,⟨(R Z3075 u64 64),Z7490,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4346 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1740 106),Z5717,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6835,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7687 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,Z7714,(R u1 Z13 1)⟩,⟨Z914,(R Z4410 u124 124),Z914,Z914⟩,⟨Z1803,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1803,Z1803⟩,⟨Z2610,Z6912,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R Z4700 u124 124),Z1113,Z1113⟩,⟨Z1968,(R Z6100 u64 64),Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z7071 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨Z1299,(R Z5112 u124 124),Z1299,Z1299⟩,⟨(R u106 Z2164 106),Z6418,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),(R Z7292 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4228 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),Z5407,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u77 Z2339 77),(R Z6649 u64 64),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3200,Z7568,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7735 u31 31),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R Z4526 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z6956,Z2662,Z2662⟩⟩,⟨⟨(R Z254 u14 14),Z3738,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1151 u31 31),(R (R Z4930 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z505,Z4060,Z505,Z505⟩,⟨(R Z1338 u74 74),(R (R Z5173 u48 48) u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2196,Z6482,Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z7439,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z735 77),Z4268,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1599,(R Z5494 u91 91),Z1599,Z1599⟩,⟨(R u78 Z2394 78),Z6720,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3247,(R Z7617 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,(R (R Z7786 u31 31) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4620,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2704 120),Z6987,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z316,Z3792,Z316,Z316⟩,⟨Z1174,(R Z5009 u124 124),Z1174,Z1174⟩,⟨Z2024,Z6298,Z2024,Z2024⟩,⟨(R u120 Z2893 120),Z7228,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4124,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R (R Z5278 u48 48) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2226,(R Z6530 u64 64),Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R (R Z7460 u31 31) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z756,Z4310,Z756,Z756⟩,⟨(R u65 Z1689 65),(R (R Z5570 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,(R Z6805 u64 64),Z2443,Z2443⟩,⟨Z3337,(R Z7655 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3635,Z7837,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6042,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z7023,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3839,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1221 120),(R Z5070 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2066 120),Z6354,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2910 120),Z7254,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4172,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1474,(R Z5326 u91 91),Z1474,Z1474⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6568 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7501,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4358 u91 91) u124 124),Z864,Z864⟩,⟨(R u106 Z1749 106),(R (R Z5725 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z7693,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z7719,(R u1 Z17 1)⟩,⟨Z922,Z4484,Z922,Z922⟩,⟨Z1814,(R Z5808 u124 124),Z1814,Z1814⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,Z4708,Z1118,Z1118⟩,⟨Z1972,(R Z6118 u74 74),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7081 u64 64) u74 74),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z3882,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1310,(R Z5135 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2176 106),Z6442,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z7412,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4236,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u78 Z1532 78),Z5417,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6662,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3208,(R Z7579 u31 31),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R (R Z7740 u31 31) u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,Z6968,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z268 78),Z3746,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1157,(R (R Z4945 u48 48) u112 112),Z1157,Z1157⟩,⟨Z2007,Z6189,Z2007,Z2007⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7190,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z517,Z4068,Z517,Z517⟩,⟨(R Z1363 u31 31),Z5185,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2210,Z6493,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7443 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z739,(R (R Z4286 u48 48) u112 112),Z739,Z739⟩,⟨(R Z1603 u96 96),(R (R Z5506 u91 91) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2414,(R Z6737 u74 74),Z2414,Z2414⟩,⟨Z3259,Z7633,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,Z7803,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4632,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z5986,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z6991 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z327,Z3799,Z327,Z327⟩,⟨Z1179,(R (R Z5022 u48 48) u112 112),Z1179,Z1179⟩,⟨Z2028,Z6310,Z2028,Z2028⟩,⟨(R u120 Z2898 120),Z7235,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4133,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5285 u48 48) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2233,Z6537,Z2233,Z2233⟩,⟨(R u121 Z3036 121),(R Z7478 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4322 u91 91),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1700 65),(R (R Z5656 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2447,Z6821,Z2447,Z2447⟩,⟨Z3352,Z7663,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,(R Z7845 u64 64),(R u68 Z164 68)⟩,⟨Z1076,(R (R Z4668 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1944,Z6058,Z1944,Z1944⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3859,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z5076,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7262 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4184,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1484,(R (R Z5356 u48 48) u112 112),Z1484,Z1484⟩,⟨(R u106 Z2272 106),(R Z6594 u31 31),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,(R Z4364 u91 91),Z887,Z887⟩,⟨Z1770,(R (R (R Z5735 u48 48) u112 112) u124 124),Z1770,Z1770⟩,⟨Z2576,(R Z6873 u64 64),Z2576,Z2576⟩,⟨Z3412,(R Z7699 u31 31),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7707,(R u1 Z5 1)⟩,⟨Z897,Z4390,Z897,Z897⟩,⟨Z1788,(R Z5744 u124 124),Z1788,Z1788⟩,⟨Z2598,(R (R Z6892 u31 31) u74 74),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z169 68),Z3682,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R Z4682 u124 124),Z1093,Z1093⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z7036 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6398 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2926 57),Z7280,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4196 u91 91),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1501 32),(R Z5387 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2319 u13 13),Z6618,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3179 u64 64),Z7527,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7726 u64 64),(R u65 Z23 65)⟩,⟨Z942,Z4490,Z942,Z942⟩,⟨(R u4 Z1822 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,Z6940,Z2647,Z2647⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3727,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨Z1977,(R (R Z6134 u31 31) u74 74),Z1977,Z1977⟩,⟨(R u117 Z2787 117),(R Z7122 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z3914 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1316,(R Z5162 u124 124),Z1316,Z1316⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6454,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2943 121),Z7428,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z723,Z4250,Z723,Z723⟩,⟨Z1544,(R (R Z5478 u91 91) u124 124),Z1544,Z1544⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6702,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7586,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7763,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4596 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5868,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2688 u56 56),Z6979,(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z1163,Z4977,Z1163,Z1163⟩,⟨Z2013,Z6206,Z2013,Z2013⟩,⟨(R u117 Z2845 117),Z7198,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4095 u48 48) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,Z5207,Z1394,Z1394⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,⟨Z2999,(R Z7453 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z745 77),Z4294,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u32 Z1623 32),(R (R Z5552 u48 48) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2419,Z6780,Z2419,Z2419⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7643 u31 31),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3614,Z7819,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R Z4649 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),(R Z7005 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z333,Z3806,Z333,Z333⟩,⟨(R u32 Z1187 32),(R (R Z5037 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2052 u48 48),Z6326,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2903 120),Z7242,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4156,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5297 u48 48) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2238,Z6549,Z2238,Z2238⟩,⟨Z3072,Z7486,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z4340 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),(R (R Z5691 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2452 u112 112),Z6831,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3372,Z7682,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R Z7711 u64 64),(R u1 Z10 1)⟩,⟨Z908,(R (R Z4395 u48 48) u112 112),Z908,Z908⟩,⟨Z1796,Z5795,Z1796,Z1796⟩,⟨Z2605,Z6906,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z173 68),Z3690,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,Z4690,Z1103,Z1103⟩,⟨Z1962,Z6090,Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R Z7048 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5107,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6409,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7289 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4218,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1507,(R (R (R Z5400 u48 48) u112 112) u124 124),Z1507,Z1507⟩,⟨(R u77 Z2330 77),Z6634,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3183,Z7562,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7731 u64 64),(R u65 Z27 65)⟩,⟨Z966,Z4512,Z966,Z966⟩,⟨(R u4 Z1831 4),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6944,Z2659,Z2659⟩⟩,⟨⟨(R Z250 u14 14),Z3733,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨Z1986,(R Z6150 u74 74),Z1986,Z1986⟩,⟨(R u53 Z2817 53),(R (R Z7127 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3954,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1335 u74 74),(R Z5169 u124 124),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2190,Z6470,Z2190,Z2190⟩,⟨(R u57 Z2947 57),(R Z7435 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z732 77),Z4258,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1593,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),Z1593,Z1593⟩,⟨(R u106 Z2391 106),(R Z6712 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3243,Z7595,Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7778 u31 31),Z88⟩,⟨(R u68 Z1002 68),Z4616,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u120 Z2693 120),Z6984,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z303,Z3786,Z303,Z303⟩,⟨Z1167,(R (R Z5005 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2021,Z6226,Z2021,Z2021⟩,⟨(R u120 Z2890 120),Z7212,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4112 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1401 32),Z5234,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2223,Z6522,Z2223,Z2223⟩,⟨(R u57 Z3003 57),(R Z7457 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z749,Z4306,Z749,Z749⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5566 u48 48) u112 112),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2438,Z6787,Z2438,Z2438⟩,⟨Z3323,Z7649,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,(R Z7831 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z4654 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,(R Z6026 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2735 53),(R Z7015 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u56 56),Z5059,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6342,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 Z2907 120),Z7246,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z4163 u48 48) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R (R Z1471 u13 13) u31 31),(R Z5318 u91 91),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R Z7492 u31 31),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4348 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1743 106),(R (R Z5718 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6836,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,(R Z7688 u31 31),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,Z7715,(R u1 Z14 1)⟩,⟨Z915,(R Z4412 u124 124),Z915,Z915⟩,⟨Z1805,(R (R Z5800 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2611,Z6913,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z188 1),Z3716,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z1969,(R Z6102 u74 74),Z1969,Z1969⟩,⟨(R u53 Z2763 53),(R (R Z7073 u31 31) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5113,Z1300,Z1300⟩,⟨(R u106 Z2167 106),Z6422,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2935 121),Z7400,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4230,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1515 32),Z5411,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2342,(R Z6650 u64 64),Z2342,Z2342⟩,⟨Z3205,Z7576,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7736 u31 31),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4528 u48 48) u112 112),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5845 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R Z6958 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z262 78),Z3739,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1153 u31 31),Z4935,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2003,Z6178,Z2003,Z2003⟩,⟨(R u53 Z2821 53),(R (R Z7141 u31 31) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z512,(R Z4062 u91 91),Z512,Z512⟩,⟨(R Z1339 u74 74),(R (R (R Z5175 u48 48) u112 112) u124 124),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7440,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z736,Z4272,Z736,Z736⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5496 u91 91) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3255,(R Z7622 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,(R Z7791 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4622 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z5974,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2705 120),Z6988,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z317,Z3793,Z317,Z317⟩,⟨Z1176,Z5010,Z1176,Z1176⟩,⟨Z2025,Z6302,Z2025,Z2025⟩,⟨(R u120 Z2895 120),(R Z7229 u31 31),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4126,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1407 32),Z5279,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2228,(R Z6533 u31 31),Z2228,Z2228⟩,⟨(R u57 Z3013 57),Z7471,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4311,Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5571 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z6818,Z2444,Z2444⟩,⟨Z3339,(R Z7657 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,(R Z7841 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4665 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z6046,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z7024,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1224 120),Z5071,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z6358,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2911 120),(R Z7256 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z4178 u124 124),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1475,(R (R Z5333 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2266 u42 42),(R Z6570 u31 31),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7502,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,(R (R Z4359 u91 91) u124 124),Z879,Z879⟩,⟨(R u106 Z1755 106),Z5731,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6852 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7694,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,Z7720,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4485 u48 48) u112 112),Z935,Z935⟩,⟨Z1815,(R (R Z5817 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2635,Z6934,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3722,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R Z4722 u124 124),Z1119,Z1119⟩,⟨Z1973,(R Z6122 u74 74),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7098 u31 31) u74 74),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3883,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1311,Z5136,Z1311,Z1311⟩,⟨(R u106 Z2179 106),(R Z6446 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2939 121),(R Z7414 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,(R Z4242 u124 124),Z705,Z705⟩,⟨Z1533,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1533,Z1533⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6666,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3209,Z7580,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7747 u64 64),Z35⟩,⟨(R u4 Z980 4),Z4592,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R Z5852 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2674,(R Z6970 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z269 78),Z3749,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1158,(R Z4949 u124 124),Z1158,Z1158⟩,⟨Z2008,Z6190,Z2008,Z2008⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7191,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z526,Z4076,Z526,Z526⟩,⟨(R Z1364 u31 31),Z5186,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2212,Z6494,Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z7444 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z740,(R (R Z4287 u48 48) u112 112),Z740,Z740⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5507 u91 91) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2415,(R Z6740 u74 74),Z2415,Z2415⟩,⟨Z3260,(R Z7634 u31 31),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,Z7806,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4640 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5989,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),(R Z6992 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨Z1180,Z5028,Z1180,Z1180⟩,⟨Z2029,(R Z6314 u31 31),Z2029,Z2029⟩,⟨(R u120 Z2899 120),(R Z7237 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4134,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5292 u48 48) u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2234,Z6538,Z2234,Z2234⟩,⟨(R u121 Z3037 121),Z7480,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4324 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1703 65),(R (R Z5673 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u112 112),Z6823,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3353,(R Z7666 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,(R Z7847 u64 64),(R u68 Z165 68)⟩,⟨Z1081,(R (R Z4670 u48 48) u112 112),Z1081,Z1081⟩,⟨Z1945,Z6061,Z1945,Z1945⟩,⟨(R u117 Z2745 117),Z7031,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5081 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z7263 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4185,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u77 Z1485 77),Z5357,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6602,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7512,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,(R Z4366 u91 91),Z888,Z888⟩,⟨Z1771,(R (R Z5736 u48 48) u112 112),Z1771,Z1771⟩,⟨Z2581,(R Z6882 u64 64),Z2581,Z2581⟩,⟨Z3413,(R Z7701 u31 31),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,Z7708,(R u1 Z7 1)⟩,⟨Z899,Z4392,Z899,Z899⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨Z2599,(R Z6898 u74 74),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z170 68),Z3683,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,(R Z4684 u124 124),Z1098,Z1098⟩,⟨Z1957,Z6074,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z7038 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5103,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6402,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2927 57),(R Z7282 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4198,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R u32 Z1502 32),(R (R Z5390 u48 48) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2320 u13 13),Z6622,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3180 u64 64),(R Z7530 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3493,Z7727,(R u65 Z24 65)⟩,⟨Z950,Z4493,Z950,Z950⟩,⟨(R u4 Z1825 4),Z5827,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z6941,Z2648,Z2648⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3729,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1126,Z4732,Z1126,Z1126⟩,⟨Z1981,(R Z6138 u74 74),Z1981,Z1981⟩,⟨(R u117 Z2788 117),(R Z7123 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3939,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z5164,Z1319,Z1319⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6460 u31 31),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2944 121),Z7431,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z4252,(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R u78 Z1545 78),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2382,(R Z6705 u64 64),Z2382,Z2382⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7587 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,(R Z7765 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5872 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2689 u56 56),(R Z6981 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z291,Z3778,Z291,Z291⟩,⟨Z1164,(R (R Z4995 u48 48) u112 112),Z1164,Z1164⟩,⟨Z2014,Z6210,Z2014,Z2014⟩,⟨(R u117 Z2846 117),Z7200,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4096 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1395 32),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2220,Z6510,Z2220,Z2220⟩,⟨(R u57 Z3000 57),(R Z7454 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u77 Z746 77),Z4296,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2420,Z6781,Z2420,Z2420⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3615,(R Z7822 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R (R Z4650 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R u53 Z2729 53),(R Z7006 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3809,Z334,Z334⟩,⟨(R u32 Z1190 32),(R (R (R Z5039 u48 48) u112 112) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2053 u56 56),Z6330,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2904 120),Z7243,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4160,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,Z5302,Z1447,Z1447⟩,⟨Z2239,Z6553,Z2239,Z2239⟩,⟨(R Z3073 u64 64),(R Z7487 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),(R (R Z5692 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6833,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7684 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,Z7712,(R u1 Z11 1)⟩,⟨Z911,(R (R Z4396 u48 48) u112 112),Z911,Z911⟩,⟨Z1799,(R (R Z5796 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2607,Z6907,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,Z4692,Z1105,Z1105⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u53 Z2760 53),(R Z7050 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R (R Z5108 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2126 121),Z6410,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z7290,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4222,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1509,(R (R Z5401 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u77 Z2334 77),Z6642,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3196,(R Z7566 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7733 u31 31),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z4520,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5841 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z6945 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨Z1135,Z4925,Z1135,Z1135⟩,⟨Z1995,(R Z6162 u74 74),Z1995,Z1995⟩,⟨(R u53 Z2818 53),(R (R Z7128 u31 31) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4052,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1336,Z5171,Z1336,Z1336⟩,⟨Z2193,Z6474,Z2193,Z2193⟩,⟨(R u57 Z2948 57),Z7436,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z733 77),Z4260,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1594,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1594,Z1594⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6716,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3244,(R Z7596 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3574,(R Z7779 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4617,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5958 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2698 120),Z6985,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z304,Z3787,Z304,Z304⟩,⟨Z1169,Z5006,Z1169,Z1169⟩,⟨Z2022,(R Z6230 u64 64),Z2022,Z2022⟩,⟨(R u120 Z2891 120),Z7216,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4116,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1403,(R (R Z5251 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z7458 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z750,Z4308,Z750,Z750⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5567 u48 48) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2439,(R Z6792 u64 64),Z2439,Z2439⟩,⟨Z3325,(R Z7651 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3632,(R Z7832 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R (R Z4656 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,(R Z6030 u74 74),Z1933,Z1933⟩,⟨(R u53 Z2736 53),Z7018,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1212 120),Z5064,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),(R Z6346 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2908 120),(R Z7247 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z4164 u48 48) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R Z1472 u13 13),(R (R (R Z5320 u48 48) u91 91) u112 112),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2250,(R Z6565 u64 64),Z2250,Z2250⟩,⟨(R Z3078 u64 64),Z7499,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4350 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,Z7691,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R Z7717 u64 64),(R u1 Z15 1)⟩,⟨Z916,Z4414,Z916,Z916⟩,⟨Z1808,(R (R Z5801 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2613,Z6914,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,Z4704,Z1115,Z1115⟩,⟨Z1970,(R Z6110 u74 74),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7077 u74 74),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3880,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨(R u106 Z2173 106),Z6426,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),(R Z7402 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4232,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1518,(R Z5415 u124 124),Z1518,Z1518⟩,⟨Z2348,(R Z6652 u64 64),Z2348,Z2348⟩,⟨Z3206,(R Z7577 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R Z7738 u31 31),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4536,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5846 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6960,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z263 78),Z3741,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1155 u31 31),(R Z4937 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2004,Z6182,Z2004,Z2004⟩,⟨(R u53 Z2822 53),(R (R (R Z7144 u31 31) u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z514,(R Z4064 u91 91),Z514,Z514⟩,⟨(R Z1340 u74 74),(R (R Z5176 u48 48) u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2204,(R Z6490 u64 64),Z2204,Z2204⟩,⟨(R u57 Z2955 57),Z7441,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z737,Z4284,Z737,Z737⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5500 u91 91) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2412,(R Z6730 u64 64),Z2412,Z2412⟩,⟨Z3256,(R Z7626 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R (R Z7793 u31 31) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4624 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z5978,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u124 124),Z6989,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z322,Z3795,Z322,Z322⟩,⟨Z1177,Z5011,Z1177,Z1177⟩,⟨Z2026,Z6306,Z2026,Z2026⟩,⟨(R u120 Z2896 120),Z7230,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4128,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,Z5280,Z1409,Z1409⟩,⟨Z2230,(R Z6534 u31 31),Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R Z7473 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4312,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1694 65),(R Z5584 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2445,Z6819,Z2445,Z2445⟩,⟨Z3341,(R (R Z7659 u31 31) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,(R Z7842 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4666 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨(R u117 Z2741 117),(R Z7026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),Z5072,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2072 120),Z6361,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2914 57),(R Z7259 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z4180 u124 124),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u77 Z1476 77),Z5338,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6578 u31 31),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7503 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R (R Z4360 u91 91) u124 124),Z882,Z882⟩,⟨Z1761,(R (R Z5732 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2560,(R (R Z6855 u31 31) u64 64),Z2560,Z2560⟩,⟨Z3386,(R Z7696 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z7721,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4486 u48 48) u112 112),Z938,Z938⟩,⟨Z1816,(R (R Z5818 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2639,Z6935,Z2639,Z2639⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3724,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1121,(R Z4724 u124 124),Z1121,Z1121⟩,⟨Z1974,(R Z6126 u74 74),Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R Z7108 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,(R (R Z5141 u48 48) u112 112),Z1312,Z1312⟩,⟨(R u106 Z2183 106),(R Z6448 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2940 121),Z7423,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z710,(R Z4244 u124 124),Z710,Z710⟩,⟨(R u78 Z1534 78),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6678,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3211,Z7581,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7753 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4593 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5856,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z6972,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z274 78),Z3750,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1160,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1160,Z1160⟩,⟨Z2009,Z6193,Z2009,Z2009⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7192,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,⟨Z1365,(R Z5190 u124 124),Z1365,Z1365⟩,⟨Z2214,(R Z6497 u31 31),Z2214,Z2214⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7449,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4288 u48 48) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u32 Z1617 32),(R (R Z5525 u48 48) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2416,Z6749,Z2416,Z2416⟩,⟨Z3261,Z7639,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3595,(R Z7807 u64 64),(R u4 Z145 4)⟩,⟨Z1023,Z4644,Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z5990,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6998,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z329,Z3801,Z329,Z329⟩,⟨Z1181,(R (R Z5029 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2030,(R Z6316 u31 31),Z2030,Z2030⟩,⟨(R u120 Z2900 120),Z7238,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z577 68),Z4135,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5293 u48 48) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2235,Z6541,Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z7482 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4326 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1706,(R (R Z5680 u48 48) u112 112),Z1706,Z1706⟩,⟨(R Z2449 u112 112),(R Z6828 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3649,(R Z7848 u64 64),(R u68 Z166 68)⟩,⟨Z1087,(R (R Z4672 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z7033 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),Z5086,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),Z6378,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R (R Z7264 u31 31) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 Z637 77),Z4186,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u77 Z1487 77),(R (R Z5366 u48 48) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7513 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z889,(R Z4368 u91 91),Z889,Z889⟩,⟨Z1773,(R (R Z5737 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2582,(R Z6884 u74 74),Z2582,Z2582⟩,⟨Z3415,(R Z7702 u31 31),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,Z7709,(R u1 Z8 1)⟩,⟨Z901,(R (R Z4393 u48 48) u112 112),Z901,Z901⟩,⟨Z1790,Z5752,Z1790,Z1790⟩,⟨Z2601,(R (R Z6900 u64 64) u74 74),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z171 68),Z3684,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,Z4686,Z1100,Z1100⟩,⟨Z1959,Z6078,Z1959,Z1959⟩,⟨Z2753,(R Z7042 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5104,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6406,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7284,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4206,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R u32 Z1504 32),(R (R Z5397 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2321 u13 13),(R Z6626 u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3181 u64 64),(R Z7551 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,Z7728,(R u65 Z25 65)⟩,⟨Z956,Z4496,Z956,Z956⟩,⟨(R u4 Z1827 4),Z5837,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6942,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3730,Z228,Z228⟩,⟨Z1127,Z4907,Z1127,Z1127⟩,⟨Z1982,(R Z6142 u74 74),Z1982,Z1982⟩,⟨(R u117 Z2789 117),(R Z7124 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z3947 u48 48) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,(R (R Z5165 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6462,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R Z4254 u91 91),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨(R u78 Z1546 78),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2383 78),(R Z6708 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3237 u31 31),(R Z7588 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R Z7767 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5895,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z6982,Z2690,Z2690⟩⟩,⟨⟨Z301,Z3780,Z301,Z301⟩,⟨Z1165,Z5003,Z1165,Z1165⟩,⟨Z2016,Z6214,Z2016,Z2016⟩,⟨(R u117 Z2847 117),(R Z7201 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u91 91),Z4104,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1398,(R (R Z5228 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2221,Z6514,Z2221,Z2221⟩,⟨(R u57 Z3001 57),(R Z7455 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 Z747 77),(R Z4302 u124 124),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5559 u48 48) u112 112),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2421,Z6782,Z2421,Z2421⟩,⟨Z3319,Z7646,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3616,(R Z7826 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R Z4652 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z7007 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),(R (R Z5040 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6334,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2905 120),Z7244,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4161 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u31 31),(R Z5310 u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2240,Z6557,Z2240,Z2240⟩,⟨(R Z3074 u64 64),(R Z7488 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u42 42),(R Z5695 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6834,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7686 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,Z7713,(R u1 Z12 1)⟩,⟨Z913,Z4398,Z913,Z913⟩,⟨Z1802,(R (R Z5797 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2608,Z6910,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3692,Z175,Z175⟩,⟨Z1108,(R Z4698 u124 124),Z1108,Z1108⟩,⟨Z1966,(R Z6098 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨Z1288,Z5110,Z1288,Z1288⟩,⟨(R u106 Z2163 106),(R Z6414 u31 31),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2933 121),(R Z7291 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R (R Z4226 u48 48) u112 112),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u32 Z1511 32),(R (R Z5402 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u77 Z2336 77),Z6646,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3199,Z7567,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z7734 u31 31),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),Z4524,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5842 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z6950 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R Z253 u14 14),Z3737,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1141,Z4929,Z1141,Z1141⟩,⟨Z1998,(R (R Z6166 u64 64) u74 74),Z1998,Z1998⟩,⟨(R u53 Z2819 53),(R Z7133 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,⟨(R Z1337 u74 74),(R (R Z5172 u48 48) u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2194,Z6478,Z2194,Z2194⟩,⟨(R u57 Z2950 57),Z7438,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z734 77),Z4266,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1595,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1595,Z1595⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6719,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3246,(R Z7599 u31 31),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,(R (R Z7781 u31 31) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4618,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2699 120),Z6986,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z306,Z3789,Z306,Z306⟩,⟨Z1172,Z5007,Z1172,Z1172⟩,⟨Z2023,Z6294,Z2023,Z2023⟩,⟨(R u120 Z2892 120),(R Z7226 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4122,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R (R Z5261 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2225,(R Z6529 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z7459 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z751,Z4309,Z751,Z751⟩,⟨(R u1 Z1663 1),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,(R Z6797 u31 31),Z2441,Z2441⟩,⟨Z3331,(R Z7653 u31 31),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,Z7835,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z6034,Z1935,Z1935⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1218 120),(R (R Z5066 u48 48) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2060,Z6350,Z2060,Z2060⟩,⟨(R u120 Z2909 120),(R Z7248 u31 31),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z4166,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z5325 u91 91),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨Z2252,(R Z6566 u64 64),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7500 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,(R Z4352 u91 91),Z859,Z859⟩,⟨(R u106 Z1746 106),Z5724,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6839 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7692,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7718,(R u1 Z16 1)⟩,⟨Z917,Z4418,Z917,Z917⟩,⟨Z1813,Z5806,Z1813,Z1813⟩,⟨Z2623,Z6915,Z2623,Z2623⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3719,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1116,Z4706,Z1116,Z1116⟩,⟨Z1971,(R Z6114 u74 74),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7079 u74 74),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3881,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1305,(R (R Z5131 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u106 Z2174 106),Z6430,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),Z7408,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4234,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1531,(R Z5416 u124 124),Z1531,Z1531⟩,⟨Z2356,Z6654,Z2356,Z2356⟩,⟨Z3207,Z7578,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R Z7739 u31 31),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4544 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z6964,Z2668,Z2668⟩⟩,⟨⟨Z264,Z3745,Z264,Z264⟩,⟨Z1156,Z4941,Z1156,Z1156⟩,⟨Z2005,Z6186,Z2005,Z2005⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7171 u64 64) u74 74),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,⟨Z1349,(R (R Z5177 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2207,(R Z6492 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7442,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z738,(R (R Z4285 u48 48) u112 112),Z738,Z738⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5502 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2413,(R Z6733 u74 74),Z2413,Z2413⟩,⟨Z3258,Z7627,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R (R Z7795 u31 31) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4628,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z5982,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6990,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,Z3797,Z323,Z323⟩,⟨Z1178,Z5021,Z1178,Z1178⟩,⟨Z2027,Z6309,Z2027,Z2027⟩,⟨(R u120 Z2897 120),Z7232,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4130 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1413 32),(R Z5282 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2232,(R Z6536 u31 31),Z2232,Z2232⟩,⟨(R u57 Z3015 57),Z7476,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4314 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1698 65),Z5586,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2446,(R Z6820 u31 31),Z2446,Z2446⟩,⟨Z3351,Z7661,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,Z7843,(R u68 Z163 68)⟩,⟨Z1070,(R (R Z4667 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1942,Z6054,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z7028,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3858,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,Z5074,Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z6362,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2916 57),(R Z7261 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4182,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u77 Z1481 77),Z5339,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u106 Z2270 106),(R Z6590 u31 31),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7504,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,(R Z4362 u91 91),Z885,Z885⟩,⟨Z1765,(R (R Z5733 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2575,(R Z6868 u64 64),Z2575,Z2575⟩,⟨Z3390,(R Z7698 u31 31),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨Z940,(R (R Z4487 u48 48) u112 112),Z940,Z940⟩,⟨Z1817,(R (R (R Z5820 u48 48) u112 112) u124 124),Z1817,Z1817⟩,⟨Z2645,Z6936,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1123,(R Z4726 u124 124),Z1123,Z1123⟩,⟨Z1975,(R Z6129 u74 74),Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R (R Z7109 u31 31) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1314,(R (R Z5158 u48 48) u112 112),Z1314,Z1314⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6450,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z712,Z4246,Z712,Z712⟩,⟨(R u78 Z1536 78),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2379 106),Z6682,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3232 u64 64),Z7582,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3543,(R Z7758 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4594 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5862,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R Z6973 u31 31),Z2680,Z2680⟩⟩,⟨⟨Z277,Z3756,Z277,Z277⟩,⟨Z1161,(R (R Z4963 u91 91) u124 124),Z1161,Z1161⟩,⟨Z2010,Z6194,Z2010,Z2010⟩,⟨(R u117 Z2843 117),(R Z7193 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4092,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1366 u31 31),Z5192,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2215,(R Z6498 u31 31),Z2215,Z2215⟩,⟨(R u121 Z2981 121),Z7450,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z743 77),Z4290,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u32 Z1618 32),Z5534,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2417,Z6752,Z2417,Z2417⟩,⟨Z3263,Z7641,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3596,Z7810,(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z4646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z5998,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),(R Z7000 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3803,Z330,Z330⟩,⟨Z1182,Z5035,Z1182,Z1182⟩,⟨Z2031,Z6318,Z2031,Z2031⟩,⟨(R u120 Z2901 120),(R Z7239 u31 31),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5295 u48 48) u112 112) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2236,Z6545,Z2236,Z2236⟩,⟨(R (R Z3050 u91 91) u124 124),Z7483,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z811,(R Z4328 u91 91),Z811,Z811⟩,⟨Z1712,(R (R Z5688 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2450 u112 112),Z6829,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3357,(R Z7677 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,(R Z7850 u64 64),(R u68 Z167 68)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨Z1951,(R Z6065 u31 31),Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z7034,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3862,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5087,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6382,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),Z7275,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4190,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1495,Z5368,Z1495,Z1495⟩,⟨Z2316,Z6610,Z2316,Z2316⟩,⟨Z3158,Z7518,Z3158,Z3158⟩⟩,⟨⟨Z890,Z4374,Z890,Z890⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨Z2584,(R Z6886 u74 74),Z2584,Z2584⟩,⟨Z3417,(R (R Z7704 u31 31) u64 64),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34474 ok34474)
