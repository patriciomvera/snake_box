import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s21046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981901273039798300) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 846759199962005526) (lf 12416524453) (lf 12416524453)) (node (lf 14295916739) (lf 990893084097576996) (lf 14295916739) (lf 14295916739)) (lf 3309861)) (node (node (lf 10403045515) (lf 810743598760230958) (lf 10403045515) (lf 10403045515)) (node (lf 797232803100295312) (lf 8560009903114404757516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426882073) (lf 7674737355146901635140) (lf 66526426882073) (lf 66526426882073)) (lf 3539291)) (node (node (lf 954862087250813060) (lf 954862085371232308) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550600218) (lf 693635710636474388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274537) (lf 95666571755566)) (node (node (lf 87971266216078) (lf 102262635233338) (lf 87971266216078) (lf 87971266216078)) (node (lf 1646665) (lf 999907978994302998) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 8926462048))) (node (node (node (lf 1597587) (lf 8322285596) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 120958896332860) (lf 12550791339) (lf 12550791339)) (node (lf 119311307530437) (lf 846767993571999782) (lf 119311307530437) (lf 119311307530437)) (lf 3424567)) (node (node (lf 11745222795) (lf 837765196524503086) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 122055186432012) (lf 64325255864341) (lf 64325255864341)) (lf 1794139) (lf 3359083)) (node (node (lf 3825410069) (lf 981886979388424246) (lf 3825410069) (lf 3825410069)) (node (lf 33538661785629) (lf 8560009907512451268628) (lf 33538661785629) (lf 33538661785629)) (lf 15973564586) (lf 98964972994612)) (node (node (lf 11208532131) (lf 119853210615886) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 747682204699901978) (lf 14564270277) (lf 14564270277)) (lf 14020088513050675347516) (lf 981879282806915100))) (node (node (node (lf 1237127) (lf 963864884029079596) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 6789068428839538032652) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406036) (lf 120958090723376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 14026940559) (lf 963865985822670894) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 693632412101591054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832845012) (lf 3449251)) (node (node (lf 32437539397651) (lf 981902372551442486) (lf 32437539397651) (lf 32437539397651)) (node (lf 1450145) (lf 990895282047123476) (lf 1450145) (lf 1450145)) (lf 1657385143260479536) (lf 9060679758)) (node (node (lf 12148088997) (lf 981901275053113428) (lf 12148088997) (lf 12148088997)) (node (lf 14832722117) (lf 990906277566218266) (lf 14832722117) (lf 14832722117)) (lf 3211529) (lf 98961281417244))) (node (node (node (lf 1253521) (lf 8486466138791496826924) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 6936669403027247153164) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 936852081955291196) (lf 135804250415255) (lf 135804250415255)) (lf 3424597)) (node (node (lf 10403111059) (lf 98964368441396) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 846754799432466446) (lf 66524279136297) (lf 66524279136297)) (lf 15570862244) (lf 94567060045852)) (node (node (lf 18143888187405) (lf 1035930175722340410) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 720658407912374294) (lf 14295802051) (lf 14295802051)) (lf 2023603) (lf 981902372551442439)) (node (node (lf 1384489) (lf 1035945570361720918) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 7305757417884556427296) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3162391) (lf 102259816349724)))) (node (node (node (node (lf 286739) (lf 116556554731548) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 846766896543399972) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 122056797044772) (lf 14430134419) (lf 14430134419)) (lf 3260711)) (node (node (lf 13624369291) (lf 981880382318624814) (lf 13624369291) (lf 13624369291)) (node (lf 3557187603) (lf 7674593209172499939340) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 999917878491414608) (lf 66526426865689) (lf 66526426865689)) (lf 3440993)) (node (node (lf 10256777027746147745798) (lf 963869284357554228) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103366643826858) (lf 990876590349172756) (lf 103366643826858) (lf 103366643826858)) (lf 128108541313192) (lf 1035923580867362862)) (node (node (lf 122056126677134) (lf 102262903865402) (lf 122056126677134) (lf 122056126677134)) (node (lf 7047028807) (lf 6125039693076896153626) (lf 7047028807) (lf 7047028807)) (lf 2023639) (lf 126452159528965))) (node (node (node (lf 172037) (lf 783720896786710572) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 14764761150) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117112149942421) (lf 120957419634726) (lf 117112149942421) (lf 117112149942421)) (lf 3227961)) (node (node (lf 2214731791) (lf 95663954706478) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 990906276626694156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12765696388194831515674) (lf 3408241)) (node (node (lf 5973155865) (lf 116553870327862) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 747678906165018644) (lf 12685107381) (lf 12685107381)) (lf 1957999) (lf 102263507501114)) (node (node (lf 12013854883) (lf 126450683084878) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 999895884634652698) (lf 15638143177) (lf 15638143177)) (lf 2023663) (lf 94566321848348))) (node (node (node (lf 598033) (lf 94566321930284) (lf 598033) (lf 598033)) (node (lf 846773498580074636) (lf 7305577262904345001996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 122060556075056) (lf 1761367) (lf 1761367)) (lf 3293509)) (node (node (lf 14027071633) (lf 981880384332185646) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 6936696425724523053070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827031) (lf 3187075)) (node (node (lf 12550627475) (lf 117656066375734) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 122055723302932) (lf 14161584323) (lf 14161584323)) (lf 974965) (lf 9060712526)) (node (node (lf 30239724216359) (lf 116556554829908) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832771213) (lf 6936723457217891975200) (lf 14832771213) (lf 14832771213)) (lf 3326217) (lf 1035926877187244060))) (node (node (node (lf 1646745) (lf 981879284820557868) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866318) (lf 990876589812301836) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076798002144061571270) (lf 990906279847919676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424599)) (node (node (lf 14161240211) (lf 837768494790950964) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750364184) (lf 120955809021966) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 108203214782563847118798886) (lf 102263641554972)) (node (node (lf 10478020867438799962132) (lf 954865382027067450) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 7674593214670058078230) (lf 1630279) (lf 1630279)) (lf 8121131093) (lf 117655797940229)) (node (node (lf 7046766631) (lf 119855089713242) (lf 7046766631) (lf 7046766631)) (node (lf 5436465169) (lf 8560136014899087638560) (lf 5436465169) (lf 5436465169)) (lf 3293463) (lf 102261024309276)))) (node (node (node (node (lf 1335429) (lf 117655797940252) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 846777891659677752) (lf 3959791659) (lf 3959791659)) (node (lf 1744981) (lf 6936768496512700645414) (lf 1744981) (lf 1744981)) (lf 3522863)) (node (node (lf 9887580933094851559428) (lf 95665833558062) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 990888684440387596) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1044956074325377112) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3359079)) (node (node (lf 14429642899) (lf 981883682867068980) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 6789122476433113088020) (lf 102816283967642) (lf 102816283967642)) (lf 892971) (lf 98964972421172)) (node (node (lf 1297054836503805968) (lf 1035944469373550670) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5973352521) (lf 720660606935629850) (lf 5973352521) (lf 5973352521)) (lf 13872496543863466164280) (lf 8926494840))) (node (node (node (lf 1220741) (lf 6862999537914772619308) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 6124958620587021942796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771141) (lf 999917875672842278) (lf 134704738771141) (lf 134704738771141)) (lf 3391803)) (node (node (lf 3288473613) (lf 7896161322331974303790) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 1044956069225103372) (lf 103915996995733) (lf 103915996995733)) (lf 121510733373595) (lf 3359091)) (node (node (lf 14563877015) (lf 126450682937398) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148527) (lf 7969786154746709934100) (lf 34638576148527) (lf 34638576148527)) (lf 7449927759) (lf 102263507877946)) (node (node (lf 10773096719422698307588) (lf 126452159529038) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107521091) (lf 7674692296060883664922) (lf 6107521091) (lf 6107521091)) (lf 3162371) (lf 963865983540641820))) (node (node (node (lf 1187975) (lf 8486340038001930223660) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 8559955859918876213260) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788950) (lf 990895284463042616) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227975)) (node (node (lf 1543675923) (lf 95665833902126) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 6936723447322287325198) (lf 34638441930775) (lf 34638441930775)) (lf 193520556703776) (lf 3416479)) (node (node (lf 14698373275) (lf 126450683084854) (lf 14698373275) (lf 14698373275)) (node (lf 945866985711370435) (lf 999917874464882708) (lf 945866985711370435) (lf 945866985711370435)) (lf 811091) (lf 116557158809684)) (node (node (lf 88858040197222780681601030) (lf 981902372954128470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960239353996) (lf 7674638256163890004000) (lf 120960239353996) (lf 120960239353996)) (lf 3162383) (lf 5234933788))) (node (node (node (lf 1006739467) (lf 1035922480617537580) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 6789122472035066576908) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 122060556173372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227993)) (node (node (lf 83417800140907063963435012) (lf 981883680853704756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 5903633724897170210836) (lf 12416622745) (lf 12416622745)) (lf 128108608413863) (lf 9060679708)) (node (node (lf 14966595739) (lf 963872581281824826) (lf 14966595739) (lf 14966595739)) (node (lf 98531217821732469624815622) (lf 7969822184643240591382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852433461) (lf 117656066375685)) (node (node (lf 3825606697) (lf 126451891093600) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 990906277968871456) (lf 5839167571) (lf 5839167571)) (lf 3522845) (lf 116553870327836)))) (node (node (node (node (lf 1204363) (lf 119854821228572) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 882808887701962812) (lf 11611234467) (lf 11611234467)) (node (lf 12544308436063486623764) (lf 6936804525309719674918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375413)) (node (node (lf 774698310208405636) (lf 8043618181331607306286) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 7674692288364302270476) (lf 1482805) (lf 1482805)) (lf 119311374647448) (lf 3539303)) (node (node (lf 2214797335) (lf 98964368785460) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 7305631310497920057364) (lf 68723570860085) (lf 68723570860085)) (lf 109412288176133264657432618) (lf 98964972765236)) (node (node (lf 1319065) (lf 117654187327566) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 990879889286758426) (lf 14027399367) (lf 14027399367)) (lf 1024123) (lf 837764092583575580))) (node (node (node (lf 188423) (lf 810742499248603180) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 5682263784414951669772) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 7674692308155511570480) (lf 121510330671253) (lf 121510330671253)) (lf 3522875)) (node (node (lf 5436219409) (lf 954858786567913518) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 990873291411587086) (lf 134702591025317) (lf 134702591025317)) (lf 999920078253801626) (lf 3252619)) (node (node (lf 12416458905) (lf 116554675683382) (lf 12416458905) (lf 12416458905)) (node (lf 1548465) (lf 990893083023835156) (lf 1548465) (lf 1548465)) (lf 16040911023) (lf 117656804573262)) (node (node (lf 11611185315) (lf 8486466160781729382484) (lf 11611185315) (lf 11611185315)) (node (lf 14698504387) (lf 8560136011600552755226) (lf 14698504387) (lf 14698504387)) (lf 3514795) (lf 95665565057052))) (node (node (node (lf 1187973) (lf 94566053691436) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 5903651734897633214476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881991) (lf 999913478834225208) (lf 122610110881991) (lf 122610110881991)) (lf 3440975)) (node (node (lf 10134659219) (lf 954862082686631988) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 6936768483318561112078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16443580581) (lf 3539325)) (node (node (lf 33537319477275) (lf 8322482230) (lf 33537319477275) (lf 33537319477275)) (node (lf 1459212463588810756) (lf 693636810148102166) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 2023669) (lf 116556286296069)) (node (node (lf 8486285992611741450374) (lf 1035945568885276758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 7969822190140798730272) (lf 44535523106831) (lf 44535523106831)) (lf 3195157) (lf 6442893340))) (node (node (node (lf 9597722763) (lf 8043591159733843034158) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 7305631306099873546252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 120960775290942) (lf 66526426882133) (lf 66526426882133)) (lf 3391835)) (node (node (lf 810731505810817156) (lf 98964368638004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064422427) (lf 6125012668180596998164) (lf 33539064422427) (lf 33539064422427)) (lf 1108016365720617126) (lf 954857687928700972)) (node (node (lf 10403111055) (lf 981886979791339578) (lf 10403111055) (lf 10403111055)) (node (lf 1035937878814244998) (lf 7969840199041750106134) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543) (lf 119855827910746)) (node (node (lf 11879653543) (lf 846753702403866636) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 999917875270189088) (lf 6107619411) (lf 6107619411)) (lf 3277089) (lf 126450682937372))))) (node (node (node (node (node (lf 548871) (lf 116554675683356) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 846761398985261082) (lf 15637749925) (lf 15637749925)) (node (lf 14295916691) (lf 846766894060372004) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 11476787339) (lf 95662746550318) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 990882087370522636) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 999917877686108228) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 1237015) (lf 8043744285419708792884) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 7231817312605183361044) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8121032777) (lf 95663954444293)) (node (node (lf 122056529363094) (lf 102262903668794) (lf 122056529363094) (lf 122056529363094)) (node (lf 4899528773) (lf 999913476552523798) (lf 4899528773) (lf 4899528773)) (lf 7986798647) (lf 9060679776))) (node (node (node (lf 1597603) (lf 126451891093532) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 122058407960636) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530389) (lf 7674692302657953431590) (lf 119311307530389) (lf 119311307530389)) (lf 3522871)) (node (node (lf 783705509597364358) (lf 954858784151945262) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538661720085) (lf 7674728317161321299980) (lf 33538661720085) (lf 33538661720085)) (lf 1558312547387064394) (lf 3457387)) (node (node (lf 5972893717) (lf 102261024309302) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 738671706910261268) (lf 68723570810925) (lf 68723570810925)) (lf 1024109) (lf 8926117942)) (node (node (lf 11476967587) (lf 1035947767908483150) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 999890387076431898) (lf 15638012101) (lf 15638012101)) (lf 1711436586065756220) (lf 94564442800156))) (node (node (node (lf 1368199) (lf 981879282806997036) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 6936642381429482881036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 122057602351152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178821)) (node (node (lf 10805715085) (lf 963865986091106350) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 999883789201260558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14967070935) (lf 3473785)) (node (node (lf 50029725442067) (lf 117654187327542) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366442483872) (lf 999902481301864468) (lf 103366442483872) (lf 103366442483872)) (lf 1657385143260282928) (lf 8322138117)) (node (node (lf 12148121765) (lf 981901275321548884) (lf 12148121765) (lf 12148121765)) (node (lf 13624713357) (lf 990910675612794906) (lf 13624713357) (lf 13624713357)) (lf 3227913) (lf 954862082686615580))) (node (node (node (lf 1384593) (lf 963864886311043116) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 693631312589963276) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631447) (lf 972880879511126076) (lf 122609976631447) (lf 122609976631447)) (lf 3490133)) (node (node (lf 12013723795) (lf 8043618184630142189620) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 7674692289463813898254) (lf 66524279136281) (lf 66524279136281)) (lf 16376168612) (lf 95666437472284)) (node (node (lf 33537319477269) (lf 102262635085882) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295834821) (lf 7969714098252183502870) (lf 14295834821) (lf 14295834821)) (lf 1728691) (lf 117654187327493)) (node (node (lf 2751782949) (lf 117656066654294) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 7674692299359418548256) (lf 1712209) (lf 1712209)) (lf 3211543) (lf 954865381221548060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902372551442460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 846767996055027750) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569923) (lf 7969930278730879074340) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 7453250302387237781643) (lf 95663954509870) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 990883186882166796) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 122060556337232) (lf 66526963769369) (lf 66526963769369)) (lf 3473761)) (node (node (lf 10256777044238889312262) (lf 963869284625989684) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103366643826842) (lf 8559982885914686996500) (lf 103366643826842) (lf 103366643826842)) (lf 909421) (lf 95665565057029)) (node (node (lf 1318945) (lf 963886874261880910) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 6493974574551758274586) (lf 5436416069) (lf 5436416069)) (lf 16577781975) (lf 126452763689062))) (node (node (node (lf 303109) (lf 7895990184446622285868) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 14898978878) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 122056931262502) (lf 121510599237829) (lf 121510599237829)) (lf 3277113)) (node (node (lf 3288473615) (lf 1035923578652573742) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 999913475881435148) (lf 101716973740197) (lf 101716973740197)) (lf 122610379350227) (lf 3441009)) (node (node (lf 10268893333) (lf 117653516173366) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 990883187419037716) (lf 12685107373) (lf 12685107373)) (lf 909415) (lf 954865384510095418)) (node (node (lf 801734203301724323) (lf 8053850190) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1663051) (lf 990893083426488346) (lf 1663051) (lf 1663051)) (lf 2023647) (lf 95661135872028))) (node (node (node (lf 598041) (lf 837764093925867564) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 7674512144379207122956) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 846777889176649784) (lf 48934106587207) (lf 48934106587207)) (lf 3342661)) (node (node (lf 14027202705) (lf 981880384600621102) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 7674566188674247294990) (lf 31339772796967) (lf 31339772796967)) (lf 53332287299617) (lf 3219847)) (node (node (lf 14698111123) (lf 119853210615862) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 990906277163565076) (lf 13624729795) (lf 13624729795)) (lf 958563) (lf 963886874261880837)) (node (node (lf 56628540153895) (lf 1035944470581657684) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832672909) (lf 747685503234785312) (lf 14832672909) (lf 14832672909)) (lf 3195149) (lf 98964099989532))) (node (node (node (lf 1646761) (lf 981879285088993324) (lf 1646761) (lf 1646761)) (node (lf 1071953480082833550) (lf 8559982881516640485388) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191327264458147414166) (lf 999913479102660668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473751)) (node (node (lf 7748434236364146507923) (lf 837768495059386420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 122055320649742) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 108203214782563297027211302) (lf 116557158711324)) (node (node (lf 10478020865789331144716) (lf 8486457139288823463994) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 56630151028807) (lf 990883187553255446) (lf 56630151028807) (lf 56630151028807)) (lf 8121131061) (lf 117656670634070)) (node (node (lf 3288670245) (lf 1035947769116541018) (lf 3288670245) (lf 3288670245)) (node (lf 6510223433) (lf 120957016981536) (lf 6510223433) (lf 6510223433)) (lf 3326231) (lf 1035930175722176540)))) (node (node (node (node (lf 1138823) (lf 117656066375708) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 120958627897400) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369429) (lf 990888686185218086) (lf 48933972369429) (lf 48933972369429)) (lf 3178801)) (node (node (lf 9887652997286160605188) (lf 837765193437495342) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12550824099) (lf 7674674273965792755724) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 1044957173837004888) (lf 119311441764553) (lf 119311441764553)) (lf 3408231)) (node (node (lf 963853893275631750) (lf 981883683135504436) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 6936696429023057936404) (lf 1548349) (lf 1548349)) (lf 811083) (lf 98964972617780)) (node (node (lf 10625756950164750401552) (lf 116556286296142) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047094345) (lf 7231844337501482516506) (lf 7047094345) (lf 7047094345)) (lf 13872496543863466033208) (lf 8322482183))) (node (node (node (lf 1351813) (lf 7896017206044386557996) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 639588117061419020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 122060555993126) (lf 119311307415701) (lf 119311307415701)) (lf 3440955)) (node (node (lf 5435957261) (lf 8043735274921919152174) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 6124985643284297842702) (lf 99517816152213) (lf 99517816152213)) (lf 122610245066907) (lf 3391859)) (node (node (lf 10805780629) (lf 8053702710) (lf 10805780629) (lf 10805780629)) (node (lf 174826577149998) (lf 990888684977258516) (lf 174826577149998) (lf 174826577149998)) (lf 7449927727) (lf 102263642095674)) (node (node (lf 10773132748219717271556) (lf 8322482254) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663171) (lf 7969840201240773361690) (lf 1663171) (lf 1663171)) (lf 3195139) (lf 981880382318559260))) (node (node (node (lf 1253511) (lf 837764096744439852) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 6124994649384040972300) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511405016791359471638) (lf 999902483717783608) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3342663)) (node (node (lf 1812111379) (lf 1035923579860729902) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 7305658328797149446158) (lf 31339772698647) (lf 31339772698647)) (lf 843875) (lf 3441021)) (node (node (lf 981886983751221386) (lf 8053850166) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 122060555845652) (lf 1613893) (lf 1613893)) (lf 811059) (lf 116557293027412)) (node (node (lf 88859811084653856798556166) (lf 8486484176279750525014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120959836651660) (lf 990888685782564896) (lf 120959836651660) (lf 120959836651660)) (lf 3244303) (lf 116553870131228))) (node (node (node (lf 1812045835) (lf 94566322470956) (lf 1812045835) (lf 1812045835)) (node (lf 3288719401) (lf 6936696424625011425292) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 1044957171957956668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277145)) (node (node (lf 83418980732527781374738436) (lf 98962489589812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 6789077440436839301140) (lf 101716906541208) (lf 101716906541208)) (lf 131407143297191) (lf 8926494748)) (node (node (lf 10805764239) (lf 8486466146488078221370) (lf 10805764239) (lf 10805764239)) (node (lf 118210990497987) (lf 990893083158052886) (lf 118210990497987) (lf 118210990497987)) (lf 2007253) (lf 117656804884566)) (node (node (lf 7046832169) (lf 126452159529056) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 999913477223612448) (lf 6107603027) (lf 6107603027)) (lf 3178785) (lf 117653516173340)))) (node (node (node (node (lf 1335435) (lf 119855089664028) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 891816086956720188) (lf 12550774955) (lf 12550774955)) (node (lf 12544308434414017740820) (lf 7674674288259443916838) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391797)) (node (node (lf 1171471) (lf 837765194645454894) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 990895281510252556) (lf 33538930286629) (lf 33538930286629)) (lf 977398781112287384) (lf 3211625)) (node (node (lf 3825410071) (lf 1035926878395613236) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 7674566191972782178324) (lf 33539064438813) (lf 33539064438813)) (lf 1958091) (lf 98965106982964)) (node (node (lf 1319057) (lf 1035945568885194830) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 8560009910810986151962) (lf 14564270279) (lf 14564270279)) (lf 1007707) (lf 94563234840604))) (node (node (node (lf 319495) (lf 837764092583657516) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 5903624713299868942348) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 7969840213335401267248) (lf 134704470204565) (lf 134704470204565)) (lf 3162431)) (node (node (lf 9731956877) (lf 954858786836348974) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 999881590177972238) (lf 134702591025301) (lf 134702591025301)) (lf 990912328639266970) (lf 3375481)) (node (node (lf 14563942553) (lf 1035944469373550646) (lf 14563942553) (lf 14563942553)) (node (lf 1548449) (lf 8560117993903508357140) (lf 1548449) (lf 1548449)) (lf 1958063) (lf 126450682937349)) (node (node (lf 12148056227) (lf 963886876543598676) (lf 12148056227) (lf 12148056227)) (node (lf 14698504331) (lf 120956614328346) (lf 14698504331) (lf 14698504331)) (lf 3547567) (lf 95665833492508))) (node (node (node (lf 1253509) (lf 94566322126892) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 6125012663782550487052) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804653084887) (lf 990910677626060856) (lf 135804653084887) (lf 135804653084887)) (lf 3457359)) (node (node (lf 10403094675) (lf 98962489393204) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 7674638246268285353998) (lf 1515577) (lf 1515577)) (lf 15637979301) (lf 3383707)) (node (node (lf 15944730714125) (lf 954865381221711930) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495683) (lf 990876590483390486) (lf 13490495683) (lf 13490495683)) (lf 2007251) (lf 116557159006292)) (node (node (lf 1035920284480454790) (lf 117655798022230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 990893083829141536) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3277077) (lf 126450682740764))) (node (node (node (lf 10403029131) (lf 810743596881182766) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 7674566187574735667212) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 122060286918718) (lf 53332287348809) (lf 53332287348809)) (lf 3440987)) (node (node (lf 954846693886673028) (lf 954862083492184116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 6493947549655459119124) (lf 34638576050203) (lf 34638576050203)) (lf 1908841) (lf 94566926483500)) (node (node (lf 14966546583) (lf 981886981401952314) (lf 14966546583) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 990895282181341206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121147495) (lf 119854821228549)) (node (node (lf 12416524455) (lf 846754801915494414) (lf 12416524455) (lf 12416524455)) (node (lf 5839151171) (lf 122060555943968) (lf 5839151171) (lf 5839151171)) (lf 3326241) (lf 8053702684))))) (node (node (node (node (node (lf 155659) (lf 1035944469373550620) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 846764697520144416) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 990895283120865316) (lf 14698602707) (lf 14698602707)) (lf 3211559)) (node (node (lf 13624270987) (lf 954858784151748654) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 6936723446222775697420) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 999913479773749318) (lf 66526963769429) (lf 66526963769429)) (lf 3375457)) (node (node (lf 47832446984211) (lf 963869282746941492) (lf 47832446984211) (lf 47832446984211)) (node (lf 94905178124557991190806554) (lf 7305604288900155785236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8121032745) (lf 95663954444295)) (node (node (lf 122056529363086) (lf 1035930176930496570) (lf 122056529363086) (lf 122056529363086)) (node (lf 5436416071) (lf 999917874599100438) (lf 5436416071) (lf 5436416071)) (lf 7986667575) (lf 8926494816))) (node (node (node (lf 7158066364012550996100) (lf 126452159528988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1044938474623098940) (lf 12550758563) (lf 12550758563)) (node (lf 121510330785989) (lf 999902482509824038) (lf 121510330785989) (lf 121510330785989)) (lf 3178809)) (node (node (lf 1187857) (lf 963865983540903982) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 8560172032700990390284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1558312547387064346) (lf 3285391)) (node (node (lf 3825475609) (lf 1035930175722176566) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810909) (lf 990882087907393556) (lf 68723570810909) (lf 68723570810909)) (lf 892973) (lf 116557158711350)) (node (node (lf 12013838499) (lf 119854821228622) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 792718200973688858) (lf 14564335817) (lf 14564335817)) (lf 1711436586065690684) (lf 1035922479140667420))) (node (node (node (lf 1630343) (lf 94564442882092) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 666609714825691148) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 999913478297354288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195205)) (node (node (lf 11879456909) (lf 981880382721572910) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 6125039686479826386958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967070935) (lf 3506553)) (node (node (lf 32437539397643) (lf 1035945568885194806) (lf 32437539397643) (lf 32437539397643)) (node (lf 4765294659) (lf 936830091722735636) (lf 4765294659) (lf 4765294659)) (lf 1657385142991847472) (lf 8926494798)) (node (node (lf 6641602578041397330052) (lf 1035944469373648980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832722061) (lf 122060555894810) (lf 14832722061) (lf 14832722061)) (lf 3260681) (lf 963869282075574300))) (node (node (node (lf 1646737) (lf 963864886579478572) (lf 1646737) (lf 1646737)) (node (lf 792729753094504590) (lf 7231817308207136849932) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609976533143) (lf 120958896029756) (lf 122609976533143) (lf 122609976533143)) (lf 3359063)) (node (node (lf 14161207443) (lf 837768493180338228) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 7969840194643703595022) (lf 66524279119897) (lf 66524279119897)) (lf 57731273252903) (lf 95666571690012)) (node (node (lf 33537319477261) (lf 102262903521338) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646789) (lf 990879889018322966) (lf 1646789) (lf 1646789)) (lf 135256306499762) (lf 117654187327495)) (node (node (lf 3288670247) (lf 1035947767908532314) (lf 3288670247) (lf 3288670247)) (node (lf 5436465225) (lf 990895282852429856) (lf 5436465225) (lf 5436465225)) (lf 3227927) (lf 963872580610506780)))) (node (node (node (node (lf 1138821) (lf 117654187327516) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 846773493613166640) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 990910676283883556) (lf 14698569875) (lf 14698569875)) (lf 3457325)) (node (node (lf 1155085) (lf 1035923578652377134) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 7231916387398939181068) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 1044956073788506192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490145)) (node (node (lf 118207768879251) (lf 981883681256456244) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366643761306) (lf 6125039689778361270292) (lf 103366643761306) (lf 103366643761306)) (lf 893027) (lf 95665565057031)) (node (node (lf 53328528777241) (lf 981901273039798350) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286981) (lf 6789122479731647971354) (lf 5973286981) (lf 5973286981)) (lf 66527500640313) (lf 126452897906790))) (node (node (node (lf 565253) (lf 783720901215895596) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 972891875365814352) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007239381) (lf 999913477626265638) (lf 134705007239381) (lf 134705007239381)) (lf 3309881)) (node (node (lf 5435957263) (lf 95665565319214) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 990910674673270796) (lf 101716973740181) (lf 101716973740181)) (lf 122610379350171) (lf 3457393)) (node (node (lf 10805780631) (lf 119852807864374) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 6789194534027151147028) (lf 12685058221) (lf 12685058221)) (lf 909391) (lf 1035930175722176517)) (node (node (lf 1351717) (lf 8322285646) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 999900282681229338) (lf 6107553867) (lf 6107553867)) (lf 1958111) (lf 837765192095219740))) (node (node (node (lf 598057) (lf 8043618180232095678508) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 990873291277369356) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106488855) (lf 7674692312553558081592) (lf 48934106488855) (lf 48934106488855)) (lf 3162439)) (node (node (lf 7674638256168252850316) (lf 1035923578652721198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796951) (lf 990879888481452046) (lf 31339772796951) (lf 31339772796951)) (lf 193520556769360) (lf 3375485)) (node (node (lf 12550627467) (lf 119854821228598) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 999913476418306068) (lf 14161600707) (lf 14161600707)) (lf 958547) (lf 963886877416013908)) (node (node (lf 56628540137507) (lf 1035944470850093140) (lf 56628540137507) (lf 56628540137507)) (node (lf 120960239354052) (lf 7674593220167616217120) (lf 120960239354052) (lf 120960239354052)) (lf 3244301) (lf 98964368424988))) (node (node (node (lf 7379454317793767374980) (lf 94566053838892) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 6125039685380314759180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 990910677894496316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490135)) (node (node (lf 1220629) (lf 954862082686828596) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 999913476015652878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 131407277777095) (lf 9060483100)) (node (node (lf 10805797015) (lf 954865383637680186) (lf 10805797015) (lf 10805797015)) (node (lf 56630687948871) (lf 6936804516513626652694) (lf 56630687948871) (lf 56630687948871)) (lf 8389566549) (lf 117655797940231)) (node (node (lf 3825541157) (lf 1035947769384976474) (lf 3825541157) (lf 3825541157)) (node (lf 14027391120) (lf 122056528609312) (lf 14027391120) (lf 14027391120)) (lf 3375389) (lf 102262634922012)))) (node (node (node (node (lf 1204359) (lf 119853210615836) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 120958628094008) (lf 3959775267) (lf 3959775267)) (node (lf 48933972254741) (lf 999895885439959078) (lf 48933972254741) (lf 48933972254741)) (lf 3244337)) (node (node (lf 11610988683) (lf 7822257252446690033710) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 990893082486964236) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 127558248792168) (lf 119311441764505) (lf 119311441764505)) (lf 3424615)) (node (node (lf 1253401) (lf 1035926877187604532) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 720657308400746516) (lf 33539064504365) (lf 33539064504365)) (lf 811051) (lf 954862085975212084)) (node (node (lf 1297089471455625232) (lf 116556554731598) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 7305631313796454940698) (lf 7047159881) (lf 7047159881)) (lf 13872496543862660726840) (lf 810742494416699420))) (node (node (node (lf 1613957) (lf 810742497369554988) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 990869992742436876) (lf 97318390292645) (lf 97318390292645)) (node (lf 134704738771093) (lf 8560118009296671146032) (lf 134704738771093) (lf 134704738771093)) (lf 3473723)) (node (node (lf 3288604689) (lf 954858784957300782) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 666610814337318926) (lf 103916265447573) (lf 103916265447573)) (lf 999920078253867210) (lf 3424627)) (node (node (lf 12416393365) (lf 8322138166) (lf 12416393365) (lf 12416393365)) (node (lf 174826577117230) (lf 828743699457835028) (lf 174826577117230) (lf 174826577117230)) (lf 7449731119) (lf 116553870327813)) (node (node (lf 99517145063587) (lf 8043744303011894837332) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794251) (lf 990895282449776666) (lf 1794251) (lf 1794251)) (lf 3260675) (lf 95663954444316))) (node (node (node (lf 1384583) (lf 837764097012875308) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 675616914080448524) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110882003) (lf 120958627594296) (lf 122610110882003) (lf 122610110882003)) (lf 3359055)) (node (node (lf 3422724115) (lf 1035923580129165358) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 990883187016384526) (lf 34638307581975) (lf 34638307581975)) (lf 811075) (lf 3473789)) (node (node (lf 18143888236565) (lf 8322285622) (lf 18143888236565) (lf 18143888236565)) (node (lf 1459205866317692932) (lf 1044956069761974292) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 679987) (lf 1035944469373550597)) (node (node (lf 88859811120682653817520134) (lf 981902374564741206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960239304844) (lf 999895885037305888) (lf 120960239304844) (lf 120960239304844)) (lf 3293455) (lf 117653515976732))) (node (node (node (lf 1812062219) (lf 810743595673223214) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 720652910354235404) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 120960238354494) (lf 1777753) (lf 1777753)) (lf 3342681)) (node (node (lf 83418980840614172431630340) (lf 1035926877187457076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 990874391325884436) (lf 1531963) (lf 1531963)) (lf 1108016365787996358) (lf 9060712476)) (node (node (lf 14966595735) (lf 963872582892437562) (lf 14966595735) (lf 14966595735)) (node (lf 127008023044291) (lf 846759197478977558) (lf 127008023044291) (lf 127008023044291)) (lf 2007221) (lf 119853210615813)) (node (node (lf 7046897705) (lf 8322482272) (lf 7046897705) (lf 7046897705)) (node (lf 5704933443) (lf 8560226086891635212320) (lf 5704933443) (lf 5704933443)) (lf 3211553) (lf 119852807864348)))) (node (node (node (node (lf 1597579) (lf 126450683084828) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 936852083230507068) (lf 11611234443) (lf 11611234443)) (node (lf 12544308436063486509076) (lf 990893084231794726) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3424565)) (node (node (lf 9961448974183116652550) (lf 8486340039101441851438) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 999902480764993548) (lf 33538930286613) (lf 33538930286613)) (lf 119311374549144) (lf 3228009)) (node (node (lf 5972893719) (lf 1035926878664048692) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 990879888884105236) (lf 68723570860077) (lf 68723570860077)) (lf 1958059) (lf 1035926879268028468)) (node (node (lf 2617548835) (lf 117655797940302) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 990882088310046746) (lf 15638012103) (lf 15638012103)) (lf 1007675) (lf 954857684640038940))) (node (node (node (lf 581639) (lf 94563234922540) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 6124985642184786214924) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 990895283926171696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244351)) (node (node (lf 10805715087) (lf 963865984212058158) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 6125012664882062114830) (lf 103915996881045) (lf 103915996881045)) (lf 999919527894007962) (lf 3408249)) (node (node (lf 14564139161) (lf 116556286296118) (lf 14564139161) (lf 14564139161)) (node (lf 1515697) (lf 846758097967349780) (lf 1515697) (lf 1515697)) (lf 7047094321) (lf 126452897726542)) (node (node (lf 99517413531813) (lf 963886876812034132) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832771275) (lf 7674728324857902694426) (lf 14832771275) (lf 14832771275)) (lf 3383707) (lf 98959670804508))) (node (node (node (lf 1384581) (lf 954857687056285740) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 6493947545257412608012) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881943) (lf 999917876880801848) (lf 122610110881943) (lf 122610110881943)) (lf 3375445)) (node (node (lf 12013707411) (lf 1035926877187260468) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 990888684574605326) (lf 31339772813337) (lf 31339772813337)) (lf 16376463556) (lf 94560953008133)) (node (node (lf 33537051025429) (lf 963872580610670650) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295802051) (lf 6125039690877872898070) (lf 14295802051) (lf 14295802051)) (lf 2007219) (lf 116557159039060)) (node (node (lf 1035923583082487942) (lf 117656066457686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551566) (lf 999900283083882528) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3293461) (lf 8053506076))) (node (node (node (lf 11476770955) (lf 8486313017503677579310) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 990879888347234316) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 14899970110) (lf 66526963769431) (lf 66526963769431)) (lf 3473755)) (node (node (lf 7822230218758660702340) (lf 8486457135990288580660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 6789095454835348815892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121032807) (lf 94567060701228)) (node (node (lf 14966546575) (lf 981886981670387770) (lf 14966546575) (lf 14966546575)) (node (lf 1035945575462789254) (lf 120956345892886) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8121147479) (lf 119854821228551)) (node (node (lf 15637749927) (lf 846758100450377748) (lf 15637749927) (lf 15637749927)) (node (lf 14430150867) (lf 1044956070567280672) (lf 14430150867) (lf 14430150867)) (lf 3359011) (lf 8322138140))))) (node (node (node (node (node (lf 286731) (lf 116556286296092) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 972865487086747680) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 999902482375606308) (lf 14430134467) (lf 14430134467)) (lf 3227943)) (node (node (lf 11476885643) (lf 963865983540707374) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 747674508118507532) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 999917877820325958) (lf 53332287332377) (lf 53332287332377)) (lf 3408225)) (node (node (lf 10256632912558071889926) (lf 8486466143189543338036) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916399648923) (lf 7674539170375017906196) (lf 103916399648923) (lf 103916399648923)) (lf 13282196222757367775272) (lf 1035923580733145134)) (node (node (lf 122056529330318) (lf 1035930177198932026) (lf 122056529330318) (lf 122056529330318)) (node (lf 5973286983) (lf 122060555862038) (lf 5973286983) (lf 5973286983)) (lf 2023655) (lf 126451891093509))) (node (node (node (lf 106501) (lf 8322482204) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 118753900298302) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785941) (lf 8560136018197622521894) (lf 121510330785941) (lf 121510330785941)) (lf 3211577)) (node (node (lf 1140973581) (lf 981880382318821422) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 990900779068473356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1558312547386998810) (lf 3375473)) (node (node (lf 5972959257) (lf 102262903357494) (lf 5972959257) (lf 5972959257)) (node (lf 68723570745373) (lf 6936723450620822208532) (lf 68723570745373) (lf 68723570745373)) (lf 8389500973) (lf 8926494774)) (node (node (lf 11476983971) (lf 119855089664078) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 990888685379911706) (lf 15638077641) (lf 15638077641)) (lf 14020088513050675347516) (lf 94566053412892))) (node (node (node (lf 335889) (lf 94566053494828) (lf 335889) (lf 335889)) (node (lf 846771849111306380) (lf 7231790286609372577804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 999917876343930928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227973)) (node (node (lf 14026940557) (lf 8486484154289517969454) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 6493974567954688507918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827035) (lf 3539321)) (node (node (lf 50031738724379) (lf 117655797940278) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 120956211675156) (lf 13356277955) (lf 13356277955)) (lf 1657384043480219696) (lf 8322138119)) (node (node (lf 1368103) (lf 116556286394452) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 990882088712699936) (lf 14832771269) (lf 14832771269)) (lf 3293449) (lf 98962489376796))) (node (node (node (lf 1384601) (lf 981879283209945132) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866342) (lf 7674539165976971395084) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653068439) (lf 122058407657532) (lf 135804653068439) (lf 135804653068439)) (lf 3408215)) (node (node (lf 12013756563) (lf 8486340042399976734772) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 990895281644470286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108203214782563847118798918) (lf 9060139036)) (node (node (lf 33537050976269) (lf 8043735281518988918842) (lf 33537050976269) (lf 33537050976269)) (node (lf 1745093) (lf 6936723451720333836310) (lf 1745093) (lf 1745093)) (lf 8389599349) (lf 1035945571099918422)) (node (node (lf 3825541159) (lf 119854821277786) (lf 3825541159) (lf 3825541159)) (node (lf 6510223439) (lf 999902482107170848) (lf 6510223439) (lf 6510223439)) (lf 3277079) (lf 981886979388424220)))) (node (node (node (node (lf 1204357) (lf 1035945568885194780) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 972874283179769904) (lf 3154485291) (lf 3154485291)) (node (lf 8043744303020015894674) (lf 6789194543922755797030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3457327)) (node (node (lf 80999653353768227677749252) (lf 95665565122606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 7674638245168773726220) (lf 12148170915) (lf 12148170915)) (node (lf 103972048106303450790821912) (lf 122060556402776) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3514795)) (node (node (lf 14429659287) (lf 8486484157588052852788) (lf 14429659287) (lf 14429659287)) (node (lf 846779546229620890) (lf 6493974571253223391252) (lf 846779546229620890) (lf 846779546229620890)) (lf 893003) (lf 95666438111278)) (node (node (lf 53328528777233) (lf 116554675683406) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047028805) (lf 6936696432321592819738) (lf 7047028805) (lf 7047028805)) (lf 13872496543863466164312) (lf 8322482181))) (node (node (node (lf 1155205) (lf 783720901484331052) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 120960775381080) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510599237781) (lf 8560226090190170095654) (lf 121510599237781) (lf 121510599237781)) (lf 3359035)) (node (node (lf 2214731789) (lf 95665833754670) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 122060555780108) (lf 103915996995749) (lf 103915996995749)) (lf 121510733439131) (lf 3482023)) (node (node (lf 12416393367) (lf 6443089974) (lf 12416393367) (lf 12416393367)) (node (lf 103916332548268) (lf 7674638249566820237332) (lf 103916332548268) (lf 103916332548268)) (lf 909359) (lf 1035930175722176519)) (node (node (lf 88253503491431971867082756) (lf 126451891093582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 846761396502233114) (lf 5302214667) (lf 5302214667)) (lf 16510730462) (lf 95662746484764))) (node (node (node (lf 79791760605869320014184452) (lf 837764095133827116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 999880490532110348) (lf 34637904994343) (lf 34637904994343)) (node (lf 12618104419557713788998) (lf 7969840217733447778360) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211591)) (node (node (lf 1204243) (lf 95665565466670) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 999887087736193038) (lf 34638441930791) (lf 34638441930791)) (lf 193520556769312) (lf 3391869)) (node (node (lf 14698111115) (lf 119855089664054) (lf 14698111115) (lf 14698111115)) (node (lf 14161633475) (lf 990910675210141716) (lf 14161633475) (lf 14161633475)) (lf 958515) (lf 981901275925528660)) (node (node (lf 56628540203047) (lf 116556555026516) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362766885004) (lf 990883188224344096) (lf 114362766885004) (lf 114362766885004)) (lf 3260685) (lf 102258474139676))) (node (node (node (lf 1138699) (lf 94566322274348) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 6493974566855176880140) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 999917877149237308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211609)) (node (node (lf 46732801187861) (lf 963869282075787316) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 999917874062229518) (lf 12416622761) (lf 12416622761)) (lf 135805324288167) (lf 126452897726492)) (node (node (lf 10805797007) (lf 954865383906115642) (lf 10805797007) (lf 10805797007)) (node (lf 98531217785703672605851654) (lf 7674674279463350894614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566517) (lf 117656804851798)) (node (node (lf 7046766629) (lf 119855089909850) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 7969930276531855818784) (lf 1728595) (lf 1728595)) (lf 3490077) (lf 102262903357468)))) (node (node (node (node (lf 1597575) (lf 1035947767908483100) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 103360737296444) (lf 11745468587) (lf 11745468587)) (node (lf 12544308436063486623812) (lf 8560081975002093977638) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309873)) (node (node (lf 11611021453) (lf 7896044228741662457902) (lf 11611021453) (lf 11611021453)) (node (lf 837768498751226002) (lf 846753699920838668) (lf 837768498751226002) (lf 837768498751226002)) (lf 119311374647496) (lf 3457383)) (node (node (lf 1677910037) (lf 98964100350004) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 7231844334202947633172) (lf 33539064504349) (lf 33539064504349)) (lf 614443) (lf 963869285229969460)) (node (node (lf 10625756950164750401552) (lf 981902372551442510) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 7674566195271317061658) (lf 13490512069) (lf 13490512069)) (lf 13872496542763149099064) (lf 94561624227868))) (node (node (node (lf 122887) (lf 810742498980167724) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 999877191997177868) (lf 97318390292621) (lf 97318390292621)) (node (lf 134705007206597) (lf 846773491130138672) (lf 134705007206597) (lf 134705007206597)) (lf 3506491)) (node (node (lf 5436088337) (lf 8486457132691753697326) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 7674512145478718750734) (lf 101716973625493) (lf 101716973625493)) (lf 999920078253867162) (lf 3506547)) (node (node (lf 14563877013) (lf 981901273039798326) (lf 14563877013) (lf 14563877013)) (node (lf 1548473) (lf 7674674278363839266836) (lf 1548473) (lf 1548473)) (lf 1958119) (lf 116557158711374)) (node (node (lf 99517413499043) (lf 963886874932985940) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663115) (lf 999902481704517658) (lf 1663115) (lf 1663115)) (lf 3416479) (lf 1035923578652311580))) (node (node (node (lf 1646727) (lf 963864884029276204) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 990874390789013516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748119) (lf 122058139222072) (lf 119311441748119) (lf 119311441748119)) (lf 3408207)) (node (node (lf 1812127763) (lf 95665834098734) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 999890386271125518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 811043) (lf 3506557)) (node (node (lf 18143888236557) (lf 126452159529014) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868501719538221060) (lf 6125012669280108625942) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 111830139851395718072385586) (lf 1035944471454072916)) (node (node (lf 783718705347707014) (lf 981902374833176662) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523139655) (lf 7674674284960909033504) (lf 44535523139655) (lf 44535523139655)) (lf 3178773) (lf 119852807667740))) (node (node (node (lf 2885804043) (lf 7822230230848925761582) (lf 2885804043) (lf 2885804043)) (node (lf 3288702993) (lf 7231844329804901122060) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348821) (lf 122059749982270) (lf 53332287348821) (lf 53332287348821)) (lf 3359067)) (node (node (lf 117110136283283) (lf 98964100202548) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399019) (lf 5903651739295679725588) (lf 34638710399019) (lf 34638710399019)) (lf 1108016365787996326) (lf 837764097751072812)) (node (node (lf 14966595727) (lf 963872583160873018) (lf 14966595727) (lf 14966595727)) (node (lf 963880284776317062) (lf 7674692293861860409366) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443416757) (lf 119853210615815)) (node (node (lf 11342766245) (lf 126452159676518) (lf 11342766245) (lf 11342766245)) (node (lf 5704933395) (lf 990910676015448096) (lf 5704933395) (lf 5704933395)) (lf 3244321) (lf 6443089948)))) (node (node (node (node (lf 1335443) (lf 8053850140) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 972880880249536572) (lf 11745452195) (lf 11745452195)) (node (lf 121510599237843) (lf 8560118003799113007142) (lf 121510599237843) (lf 121510599237843)) (lf 3522869)) (node (node (lf 11745239183) (lf 837765196256067630) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 120955674804236) (lf 31339638464533) (lf 31339638464533)) (lf 119311240331416) (lf 3309929)) (node (node (lf 2214797333) (lf 98964368982068) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 999887088138846228) (lf 68723570860061) (lf 68723570860061)) (lf 1663147) (lf 98964972961844)) (node (node (lf 87650737709102135901454371) (lf 117656066375758) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14027399365) (lf 6494001596149522546714) (lf 14027399365) (lf 14027399365)) (lf 1711436586065756268) (lf 963864884028997660))) (node (node (node (lf 1171591) (lf 954857684640120876) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 6493920523659648335884) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117540287063797563540) (lf 999902483180912688) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3350935)) (node (node (lf 11879456911) (lf 8486466139891008454702) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 6493947546356924235790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832853205) (lf 3424633)) (node (node (lf 1269787) (lf 116556554731574) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 7674692292762348781588) (lf 1515681) (lf 1515681)) (lf 1657385143260479568) (lf 8926462030)) (node (node (lf 11611218085) (lf 981901273442500692) (lf 11611218085) (lf 11611218085)) (node (lf 14027415693) (lf 7674737332057157451802) (lf 14027415693) (lf 14027415693)) (lf 3178761) (lf 837768490630152220))) (node (node (node (lf 1646725) (lf 954857687324721196) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 6789095450437302304780) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 122060556140600) (lf 119311441649815) (lf 119311441649815)) (lf 3391829)) (node (node (lf 14161191059) (lf 98964100005940) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 999895883829346318) (lf 66524279136309) (lf 66524279136309)) (lf 16376463524) (lf 94560953008135)) (node (node (lf 33537051025421) (lf 102261024473146) (lf 33537051025421) (lf 33537051025421)) (node (lf 1614019) (lf 6789122477532624715798) (lf 1614019) (lf 1614019)) (lf 2023635) (lf 981902372551442437)) (node (node (lf 1035923583015338118) (lf 1035945570093285462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758518798) (lf 846764695037116448) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3326229) (lf 8321941532))) (node (node (node (lf 13624254603) (lf 810743598491795502) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 999887087601975308) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348761) (lf 127558247841854) (lf 53332287348761) (lf 53332287348761)) (lf 3490139)) (node (node (lf 954862087049461892) (lf 954862085102796852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665754) (lf 6936669407425293664276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047274569) (lf 810743599364210734)) (node (node (lf 14966513807) (lf 1035930175722487866) (lf 14966513807) (lf 14966513807)) (node (lf 1035945575395639430) (lf 122055857520662) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147447) (lf 126450683084805)) (node (node (lf 11879653541) (lf 120956211978260) (lf 11879653541) (lf 11879653541)) (node (lf 14698586323) (lf 828752495550857252) (lf 14698586323) (lf 14698586323)) (lf 3195173) (lf 963886874261880860))))))
set_option maxRecDepth 524288 in
private def p21046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c32352c0391a991a7e2cd8d268d3b0cc467c4691826a3332180c59d060103c601480f089cf134c27341b1805606c20d9c02b036506be01581ae86ab00b41aa4357805a0d5a047c027011d024601380908127009c049410980720422085c0390215041e01c810681eb00a407a409d806e02720e9c03b03a5075601d81d483a300ec0e84359805a0d62079c02901e51a3e2ce8c9c86df00f41b74371807a0dc2274c4d309d1197e368865e8b8f1b6c2e3419f8db6067a341c6db0d21199636d866480171a9400546098d4a18222e7c6a50b9d194635c869c8c8f1ae432346078d72181a2f2c6b90bc9190635c86508c471904311461f8c82187a2f8c6410be119b6347866c8cc71a3c33145ef8d1e17ba28cc6af0a3119d635786ac8cc31b0435f461d8d821872325c6c10cc118fe31f864a8ca718fc33a46458c7e194a31dc6830d3d185e34186168c171a0c30546018d0618022d9c6cb0b65180e36586448b631b242d845fd8d9218ea2e4c6c90c05155e35b85568b8f1ac42ab419f8bfa067a027c5c9009d17062e3804e8b7f170402745b58b7e013a005c5b5001516ce2d9800a85fb167417e43058b3a0c1217fc59d05fd0c0e2ce83028b4b16642d244a78b36129a251c59b094512962cd84a48953166c2544d57808a355a680c0431a0114e60fb8538859301141644cd9806233621bdc1fd06f533760188cdc999f01ec66741d78086075a0ecc04303b1076e02181da83bf010c0ef437f808a0dfa1bcc04506f10dde022837686fb01141be41dd8086077207fc03101fd03ee01880fa81f300c407c40a3807e028a65cc0311971044e020811281fb00c407e4101806204020e2c0330389328e2cc8ca29aab16646aa45b18b62002a6aec0850a41356e11382250aca356620384090049355e1a583789aab166c2ce897c9a5f0ff42214b47953e2d1c0b08bea998f0e6c1d08350998705540b08a6896a72d4c0b08aae8c5f16643174ca1998e099a64dc4d30a66160c64d46cf9a5e1b3a64dc1cf09d1169e2cc85a68b4316642d0460d8d5e18325c7c3ad19352e265c58b0f02b629ba2d1c5990b452c361098ca094db2e24536815b1619196e357865a94e72984539815b171d29860aa816114c118be661862e9aa70a5c2b24d518b3a084c19882fc9a9f183c31a46778cee1b6c34284cc8d2b1a5436086588b871ae42e1804e8d67116422f81868bc31b242f046718da21acc2ab45d98d9617620cbc6710d7217dc0cb4d4d81a204226a5c28705162382310c6c10c411ad636086b50aad186e368861a9a9317cc2e8c6c90ba1351e33886b90bed351634b86348cd71604227866b09cd172e36585ca9a8703240364d418cba10622e2c04f0b8a19ca2cfc13d00d9111e64d856d0a1e167a21fc43f0ab6111a69fc2950526342231cc6390c821a0269ec4d1196332c433b46698d8219a269dc0cb00d934e632086389a6f09ec1334d3584f609a234bc6af0d2d34ce34384ce9a6332cc3664d2f8da21a1a32ac6cd0db61952275c4d309d534b61b684e69a572d1c0b18bea9a530e8c03644bb876a0ffc25f84ba9a4f0fe42514d258bf2348e2e2804e9933147c1128227193118a635c86289a43080c284462d8d0618b2351c3f908a1146635185189a17158c14982951a1612f268fc56d11fd16de2db86ce9a3b08841864d1b8442148268cc3670799345e110853b061215842d74d158db619da346c68709a116e62dc868c9a2711dc228449985b609bc1a14497892e01a424c4d118802100c0124d0f82a2341a238c6a70a8511ae238855f08d51a860fe81f709bd16f62de86a10a3119fe2dc867e8cf31b4433c4d0d8776342e1dc80249a130edc1d980249a0f101426284bc9a0b1504681c6cf0da21aa2680c1a903bd184611082688b7716ec3084cff8d821a52275c36d09d519ae34b86af0cd533f62538cfb8a3219f435786a2849b144428b8543049a0f7267cc21305160c1267bc52319eb16642cf4c9f89be327c2714cf38cee1b6c366460f8d5e183a29cc04303ae14e466442eb85d6013c31585c58d4a1712164c34706f10afe15f855d0591037e057819081bb037c06e856499e30a341844cef8ac2158c234445588aa116c2b24ced806204d4036437b89e20e741bd44f389e61482675c5750585339e0228ce699d307e40fb824099cf0d2c1bb4229834e08a2672c39707320f32671c21b0a41338609e83a919bd0dee021837a99bf010c0fd806c99bb036c07c4cdb83e20b9a66cc0db026a03e266bc217076a14821bdc1db00460dea66ac39907d9334e022839d00d933462c38564999f08fc04c4ccd81b60adc07c4ccb8482026601780988bff1b2c2ff4cc78086331a664c1f7008606840ed4cc783b600440364cc5808607e40ee464d8d921932661c5bd0b4f1b342d34cc18b3218bc31b85bd0b721b3433f84a5094e153428785a6997f0e9c0364cbd997a169c36685bd0c5e1ac417e85150aad32f628685110aae0bf435a86c10c6532ee0a88cae9973036407f4cb787e211dc2274cb58296053c0124cb38db618ba658c6db0d09325e64b84bc995f086c195830c995b0a341634cab88ee1332654c35f0049329e0e18ca586ce138a651c56f0a4e0c8c2d046318da218c2650c28705f9327e1d18508993b0a2c1814c9b8b360fcc2514c998976325e205840d0049) (ReplayFast.packedGroup 6 0x402767c0db01fd3ace0958eb29d9b17cc765c5e1020d3b2608c81089d8f145c2544ec5828e3b0e1fc84a48dc71b8c372806c9d8304d40804ebf8c2e09e275ec42f1bed3aee1d684a69d731b5436686751966377c29f4eb7874e3ad606583ec9b8f15d46e345c58b8a1232711c1311c453ace06c80f89d63036409581129d5f06840e24ead818a0262608c2551821383e1fc8e0e9d570a4c11283089d5313e46c184f49d4f138c10184dc9d4b0d7c2714ea3818a032c1e74ea1808200fc0c44e9f82a2342c74ec1511d3a0c42685c5631a153a7628f8225044e325a74dc3f909513a462c58de89d0f110c1e58440888f12142234de987fa37a272fc3f91d251ac626986b08967158c2594c999cbe3a443d984050f62157c2b186e30dca3a1c259c4ab096632641884e879caa39043db87b90f5e160474387b49d2733d46798a609d233a443dd4cb18cee298264eccb119393a4672f83ef1caa148c67a86cd1a2a29843d74e5f9caa397c3d98e8b0f620fe43dd85231d263a4274cc57d08fa3a5e67a8e959aee163a749ce5f0f660eb43d74e9199ea33cc2514e8b89923a2a747c6611d1b139c2c7836908ea11a2745c7b91d161edc27e852b0f5e39543dd87b50a460f9c7404e8b8b12390273dc01f03ad397e73d8e5f0f713a2626185ae9cf7131c73d4e6f9cde14fa743c47d1af939ee3dc87af0f6a39ec3d8847d1caa35f43db8e858b0e39026bec52d09a613f46be4e7f8d061b3273dce7f0986054473d84bc9d071b5433a853e9d0314fc6818cf49cff130c37186e502a2342e25e83bb1a1539f620284689a1f343c0a88e7b8a3e0c4273cc151061539de1da8d06994b15cc6524e7586a613ec26e4e7385220374163461b8c361af2209c61d0cc21ad415384130b2539c62c88e6f8cc21aaa736c2850b8d39ae32d83da9cd30c4c72b4e6794c219fc732c6d70b49398e34484cc9cab39543dd4e6189f634b272fc57f0f5539761ae83509cb715841604e598a461692656c28d195a0b0409a80fa861f15841874e578386090272ac5670f7106de1248245036e08740124e53863e1692728c56f06321682727c5230ade33d2726c3670889188e2b68cf485b3326c0e786990c460b62086c01f0032043470040e581ba3762071c11301ca038c2b24e4b8a360f3a724c3c50a41376609980fa84c7098c6ec4e47804e02cc2da4e4589da0de2721c3a90a1117ae32285ea9c8314dc2d74e3f8a1238f6033849c9c77031c1f64e39820e00240e84e37873a0df26a6c3b51a9938d628d83d09c6704ec24e4e3180d6018c1f64d058a463412717c3890b8538b61df852088631084218856481cf039c03d830702a538ae14782f29c53039c2b24e27856603e2712c1f703ad388e22f81129c43036c07d4e1f89e2142270ec0d302b603ca70dc46506ed177630085dc9c330b4c0ce81d49c2f10bc07d4e1580c21272682cd0519e9384e0ce81b29a5300d46944e11880a11b2707c57d08fa113a2bbc5771a22110a706c57f0afa2522705c5c70d75382614586b69c0f035c0834e05815602a45e84ac7816e02b45634e039aee168a700cd5908d937fe10c85209bfb06740d74dfb864e37e629385a49bef04dc0804df588ee03bc6f9c3f1083137c630e82a69bdf03bc1534ded8ace168a2e7c56d1ac9023e04785cf0bb537ae11083108ce7348c339848e9bd315dc2b24de7850a1ad2356c3190d5937961958da49bc715b42d14de18af61ad26efc5110605370e6e183029bbb14442d04ddb842e09a26ecc2170a41375e1f984a49ab70a346ad8cf09bab0c1c2b24d678aea359a6e9cd5b061d37462ba84dc9b9f144c25146678cbe199a6e6c53b0b5d372e2938cf49b0315bc6c04dc98a4e0c9c1184dc78386137a6e2c4d30b061ad26e1c517094d1afe29a86be9b8313ec27b4ca78ae6329a6dfc2211b3136f61928dbb8ade168a6dcc5c70d9936de05b8d259a4a06426dac06b00ce127a6bcc4d30b0635e2689c3f11a2536ce0fd81dc9b6313ec26f4daf86ba10f2161c28d058535d66ba85ae9b5b070c2714dab80c2127a6d4c50f19e9369e14383029b4b086c1844da3851a15926d0c21b1b31367e11282271a21367603e80989b3706dc1204d99865233c26cbc369089d365600d82969b2713ec1b484f49b2316dc67a4d8f834a07126c6c6630dad362e1a383769a4f12fc1ff8d631a4e0d9c1d4849d026e1112586cb0d0dad36262d08d3105fd361e29b858707360ea427a4d8587fa10f26c1c1fd03ad360619285a09aff0d5c31f804e9afb1ac42c78d7b8d061aea1b2c36509b935e633f85569aef16dc35e4d3388ee111e2238d329aeb14741864d738dae16826b8c26904d6087c0ed4d6f889e19a433d46178c2e17026b6c221061135ae1b384431ad3037407c4d6783860b026b2c5270b41358e1ff84bf06ce10f2223c6790b6e111a6b0c5e10b69357e2b984dc9a9b12fc1ff84b49a5b15cc693c36709b933361098ccc99f333cc67a4ccd863e16846988300997b196c33e4c9d890a1332586c5b909990bae0f882ea94c30eb4251427d84fe09f403646db8c9619ea368c569090a163a365c47d0b1d1b2610983048d83081c28446598cb219a422746bf841e146235cc4790b1d093629a824c8d6f166465e466b89a619aa223c599088d1ac62c08d2c8d5f058c53046ad8b3a)) (q (ReplayFast.packedGroup 6 0x3942507c339141d3d362b48f631f1627620e2c1c51e9a3d427e6c5890ac93f2e15785649f9300cc01882c69f8f14ec744c5891d110c062d183010d993f163308f8a84b3026c12c4fc3830e060c7e0c08101451afe1d686be9f7f0e8424f4fbd893e3ee27ddc55b08e53ee6236846b080e0de27c3c4d3075a3e1a68dc53b1a35335e29d8cd69bcf24646f3895499f333e45c74fb79a2a3eca7dac979171e257a7b4c4c702a23da27d3c5891f4d3ece4e88b8f1e3903c6068811701e120a641488409f63021c7c04a5982ce29627d7c69709d120a67d68828993b0f9c64e8b8e9cdb15fc73644f58a6e13d2705c57d1c161ae27d6c5890a763e9a7d5c6750d153ea635c890485ef0bdc28c4fa7899216ba7d2c0350066138a7d1c58908d13df61f88f7c9f43134c29883ad0a3137862698de09f3f1ae473ace75082d12e625c85648d6f0a2c2b686b68aa7154c18144b9851e12e27cecf250ac91ade1f886b69f37056c53e4f9982a20c327cbc5350a310bee68a85230b323dcc1d682fb1e3d1ade2c286b6860332cc68a83f3028e0c027cac15508311826021804509f1179e0e886090bcd3db62958f6c9c1315fc7044f9388261b4c2d144138afe0a142094f918aea368a274c52b09fa15ec2744f8f8b1239f2509c2851425239e6e888e69f1b371c473441b805200b420d4f8b89fa15ec2c84d5381ba03fa331c0210046354a2abc6630aad284e50984129f1310142b24f878a6216f27c2c02306be3d1a35cc5690d710c06254851706013d8e2b48f629f0701ec0a946b98afa1ae27c0c0e902a5370628986b48c1f183c33a82570a82071c6e04f7f89f6371a7bec4790831104e2b484129ef7147c1234f79838e13da2a9c5530a31379e2bf8de69eef2d0454d816117c93dd60b38be49ee70fcc7b8c3ad09513dbe0e78f4a9edb13f42a04f6b89f632a62ba8ca89ed30c4428e851f0b5e157c25e4f6797562f6c0ab8a949ecb146c1e64ca989ba32a426f4f638afa11e42c94f6189f606b426f4f5f97a62ccc0aa8ba686eb01141ba80249ebb146c25e4f5b818e3c52341c6830d4d285650a8a130b8d3d66044807b07a13d5e1f984a89eab010401f81869ea7032c71a4f518a12137a7a7cea70a1213727a6cf4700d60e8c0e284de9e9715ec29584fd09d235ec2c84f498b360fcc3384e9d8ad23a72654c1bb19513d1e2718ea70389396e2ac8e5a9b3708646cd4d0d844233c225cc5630522343425e440d896e12e420683bb004912d620583b909693d16011834d1e753d0e1ce83769ce339c42a046ad9ca234c43564f4185be15fc2c84d6b8ae635aa6bfc3831afd03f609a80fc9afb16046be4f398aea3ce2796c3951e593b7e08c8ede821b016c0864e438412390a71fc3a91c7d0b662c182d89a4f15cc6934f3b8a6e3cea6a1c0411a853b860908ee0833f135c0cf4e418b0e3902007c0f7001d3c261048f089e0f07f47834dfd83c637f2722c39d1c891ac629886b09c370e6470d4e05815a3812563c0b9158d358e2b98d628d4b045c352469d8b3a1a72348c0310d211eb664c87ac9dd301e47744f3f8266388276ac0bb1da936b62ba8dac9e7b0e646ab4539834214e2164c39705913cee2c38ea89e4b0a447924f39838636b41e582469e6f051c2534f358a462722799c31f10053cc634b84e89c8313247204f2f8752127a2cfc2050b3d0aee09a810105763bc221dc391017216d2214c4290876159276dcdd10389357605f80a31db63572796c1f50252170a001c02d0c8e170c00183569e57031478a4f298a3a0902793c0c1014532fe1038cbe810f022404385209e4b0a3c0124e25834238926a1c12d1a853c8e68185429e4336041428db89c2b0e641bc426b80ca3852132c26b0a3a099278fc4d30a5616f278ec4c9133106ae0dc81aa9e370c743f44f19880a130c25a4f1781863c5603d80989d3b160423c8d7c8967158c2598e9c9e272bbc64483d9190d3c462be847d0ace35f2787c0211e1d38a62e98a3881d303a4714423b84761482765c19d03a119161cd806c8baf191402740f181e23b2c2eb4ee587523b92787c45f06ed024603881610092172c048457780c20bca007c019002a003c00f85769e1b17ac1b84ee582763b92785c57308850f0e1e185209e1304f41794ee386e23b8c1ab4f0789e2076a6a3cd47032912b625684c09e0b04f41d4849a9d9b3b340c84f0381e217642fa81909e0301cc0484eff841201b22f4c62d0bd13bf61cd83769df703840894cd38406334a77cc07b1995385e06d8e169c5f00f47174ef7801e00540364ef5834a0a5a779c00d002601b2778c0dd01f50ae615c82ab0ac935fe01e83451afd03f607e82ad05761592777c2b519b101fe03e807f0a413bb612a809c9d5f07dc7574eeb84a20272774c0bb01313b9e1fe84729dcb00bc061806c9dc7180c327425f8ace168212dc25b04be1482770c0d3053e03c270fc06700d2387a0d7c1e7035d351e6a3848c9dbf07b416882e69dbb00740514e17826e385a709c1e31c253b6e041825b0145362e1cb8d8a997f032c65f4a3980ea0272357c6af1472056452142e9824a0ba2658c3f319613b6608b80d1020d06be16782e6801300240d745db8bb603ca315c033005e091a176cd230b1a18ac1764ed78256036407d4ed580f2028a769c8071382051c4b64ed18266) (q (ReplayFast.packedGroup 6 0xcdc13381c1038e13a448a41c5839606fc2638411098216641958329062615a429b8587066e3d5c3698d930382132448241c18afe0b7c50941bf839615a420881c1195e368409f81c5037e27a448c859b07e6343c260882101de27fc6f3867b1ee626b20dfc1c5039607046f28561052a0a0c6d08caf04363aac20884c10e363a146e685af029a1de4315851b0ac606fc13f83410ec63d5413e802506b633941a841bf8a363ca41228097037d1de62cc85690eca37742918cf50da6192c6f08fd6837f158c2b08763037e0bcc1a1816d08e633947de471b8b5a071426487650822125c0e581c1195e053410d8de5052a05f469a84c10b320a0c2ae8da11d5615fc2b48da90c561c6c012834b1e76333423c8a2f1c111c6e2cc87790dda1c6c6e78dbc9b53072c67181c09a6b14ec69a4da39c6a0f4c1cf83ec85b7332412441c5839632ec0e0c5690382072c16d84111a1e13046d18f570d9a15fc0e287651b523b0409f830b05063eca760cd151bad36a62cc890d1ea2219a6d1c86f123220840778321168107160e081cb1d8207040e582db082213047558feb0612157414a84c91d0a3b3c0e28e311eb10b6e0e581c11d8205440e541c183960a34185813f19e2089c28f8dbf0ad210447db84c10aea3f2465681c11f3e0b0c16d8feb1b46161c7a686bd1b5227cc7b788d09b5316dc6d48dcb10cd368e6d180e91f5d3fae28e8fa69f6f072c1468e789d833aac186830b0a3a089c2ae8ec09f670fcc2cd8fec9f5f103c00b835f1e8a32a41e683a71e9d3e7e06d8f3f0d2203ec1a18f3180c20a02656c28d058e036c6564ec18ac20a547d28f851e6128567368a151d8227fa7a8c323194628847f54def85be0a141928dee9e633b3c30480249d9f3e940e28f8500aa009274ac041007e0602705cf6313b937c66f886d29c1311e42b48f9e9b2309ec7f84d7985be3dba503c1cf0c66188416b476587e60fc44e84763821e06647e142fb89fa15fc67f866109d20b3c2c841cb8ad2072c3b18a070eca25544a5852319ea1b4c3668d151d9e254417d892e8ecb072c3b1859d05160cc43b288d11f5a27747058fad13ba14ec50389e907e6161c6c989ad0cf629823b2c1cb0ec6281c6bc87651f5a104424b828b0afe16742b48e090da63a541f884790d6a130451747658ad21d926bcc5691c823a1429b85870a4633d436986cd1b263eda666c9d91af23eca503c569199a281c4aa89430afa3e3c6c84a07999a16741458a0713ba131c7428e0b93e6134c7054a07898e3a142b4859d051615fc20884971c121b4c366864b1966377418f8e9507e211e47a886b5067614545038f1d9f2a1a3a74ac6d30cc21b5434b89d909d20b3c7a64e098b3a15a47e88ddd9fea134c40e4d919fa21f62666cccd12aa0cc47d688d0999b15a47e38e890a5214dc3b2888b12a2148c27e8cf51a0a1b541278fae8ecb0cc4466852319ea1ade36a86d30d2e198435b476393061d8c4bc89230afe166478e8fee8ec7248c2b487631fb236423b1cfc71d12226c29b897f0a4613f467a8e7f19351ade7c582cf09d1173e2028301876a12f217fc6310b6e377417e41cb9e620c042b48fd9199a173c0e589550fb2250c4a88fd108f215f427e8e94839716741458ff50396277470589f283970a2c2bf8569063e3f4435b8e090daa1b4c36687650ec627641fb83f50d2e19d43308cb30a4613f429584e90a8214fc7a6858f05fe072c0e682e3028a16c421d4ff5901a2074705c4fd1c1533362028fc71d12130c28d84bd027e3fd44aa87d91116148c6664ff59fea27cc4688ff789fa1a746a28c9a9feb0a2c67b86cd19660bfc34e831f0f693f662638e849e63260c7988d911e6225c44c185690a6e161c7ec8cf69e63248c2bf8983060215a47fa897f1f8e3a2467b889b0a521b5427e81cf1e613fd62618e849b23148c4b8856912fe13f435c8d910d793fce66482669fe3085c72b4f8f8daa1b4c34b866114522544763ce850a6e161c2618d93128528a62b484fd0a561ae4273858f12860da423a8a2789863e3a2e7c411092e134c513847913b10c066aa8569082213045148ff10b9e0fcc180857f0d6a18cc33d86d31fe63b1c67b89829d8f051c7634ff399ee2082763cec70609173e7f88411098227a44bc88151296173c18f886718ca0cb419b890d05be31527f8c5691fe23c74180c9550fb20c044914ff192f20a2c4a54fef87e615a44c18fed8a463ed667a8dcf8da61b3435a8d151b9d173e108831d0b9e34c417e4f1d8ad20a2c4c1852319ea1b3468a8fb49d9f0fcc74285370b0e364c5308f1c9a1f3b3c07f82950615342e0e784e8898b05442628d0b1a1d3fae73686cc9d3f131c74f4fe989fa139a7f3c08702a5154e18d82110a4a154a705c56907e2382a7f2ca1f0676281a7cfc5c70cba1aec7cf4fe3827e12f26a0c57d0ad20fc423c85c71a813f8613885408db7106436d84a29f2f0eb47cb4fdf8a3a09121bac3751fbb0d7c1a844898ad2122417285929eaf33d42d18527106a0c943d14301863e0c026d4c6790b6e36a47ab4fdb9b2619ea7eccd930da53f5e2b4891513b203bc7be4fd5850e3f4e10983029fa30c7c2d14fcf876a3c626c9c57d08f20fc43348661089e364c35c4f518ad20fc423c857d143e1ad224cc4fd1f1612642a045cf863a173a728c2871b72) (ReplayFast.packedGroup 6 0x16e46eb81c102aa133a22acd4d1a4e11546b1475f87f22982384c6750c691ade2cd8f868ce315b47e8461f82c23dd2086c0530219186e1968d908c3315bc790451584f6359a27acfc3017e061a25ecb5317f510ee6a88d451a15104e1458a071aa10fd62c384f485ff19ec34086b51a72145418141cd89f63de20a5c3f508260bfc1f8814b0ad207340df84850a4633d436b85b9099a0f9c47743f588260bfc2a885690b3a0b7c18c8f92839b06fc0e684c707e90fde196861e87eb0ed420982ff07e20fbc0a585690afe12f409f83f51fa20c7c36986cd0cc232cc368868f09f6084474284fd1b8e21821fac5690a4633d436986611d0a1b4427e880e839b06fc242814b0822125c20982ff07e20fcc1f785690afe130440587610ebe3f4418f81cd0da631b44e986610aea334436882af1b61073620985691fa21b4c33086d50cea1a5c18f82ff07ea0fdc2bf85231f1613f429584e90d6e0b8c170843b039a1e2a286c1a703bd104e0a582ff07e20fcc4eb84c705fe0fc40a583f313ae0fbc0df83b5102615fc14584bd027e3a144f08d7b09fa230c368853b19ae1af429088650c62083418d830285ff052c2b484110afe0a2c209861b037e125c2428e030c321454269850d19ea1b4c366864b0cd2198465986d109f619c418f82ff1fc919c63e289150f91186e2b4857f0516104c0df84850c32143467a86d30c96198420b86d106a613ec6e846198ad2167451544138296104420984d30c3206fc24b8485145e13047ec891d0c36209230cc4130a1a134c0a584110afe06fc24b8485145e130430c86d10d8619d47ec8f79136118662ba84d309f6371c26e861910e20f1c412831b145a287c29e8a0e8c33161c27a8d8b09b9104e0a585690afe0a2c2ce86b50ce219ec35e81bf090a1b442c982df08261f3438486191d0a13f448e44138afe0a2c0df859d082518662638618922b161c6cb84f48f1705142d84709828e375a383c6790d3d104e2ba84850ad219c473a42ff863e3c720e5c03d0072114a0a5ce4103961e2c18f85691fa21b346598d510da61874209866105fe130c2c48dcd0afe06fc2e786d109f613f4383870910fa052c0a78ca8839739043c581bf05fe130c2c48dcd0afe148c31186d30d9a198465986d109fa173c0e587b68f17390417f84c30b1237346c48e890a3a14a40df85cf090a04fc0a5814f0c361e2c440878d9af624723c5c57f0f1613f46bd86d1115e1b0c35e83e70cea18c448a85450a221494137868f1cd220ba3c5c57f11aa1e343c5869d0c6619847b586d09b130bfc0df84c30b12373472087bb1af6209235bc56905163f4435b8d889b5701946d54e6f8cc2398a48ac52b09fa39ba1adc68709990bfe0df8f49122a15a47d68e4105fe0cc446588c70d6e3f4217fc5690afe0a2c17f82131af60d6c4f642ff8ad2232c463831f09fa0bfc35e86d09efb34c46a84f49922a06fc7d68e410f6635ec40b435b863e148c1ad49159e9224540df461b8ad215fc16f84130c36164a7bcc52d07ce14fa6bdc57f09fa342c6bd86d09e9315a42bf83f30b3a0a2c7a4850d1f693d261f98a2b8d6a18aa48ac4c91f5a3a1448a84d311aa0cc45154915890a0fcc2b4857f051616747a486b51ef21af433d85750b262e3c48a4f79890a0fcc2b48f491ce939be73786d09c0715fc16f83191c06164a6a8c28b1aa139d62e386bd0cba39d43684f73937e11f44da4f578432075a7a8c1bf13913d3623e89bc9e830f9c2a14f3987ce13426f7c57f0b1e164c2c684cf099a02dc1c98dee9d9f04f41a14ec78cc23b062b58e611e81382e28d83d29c1315ac7a04def85c60b8469247638b3a084429285188c3f3ce40e1861f043a3a9419e87629bcf02d46924ddd874211126d4c3ad1e6d359e10b82409a6b11f42664ccd872a170a514c58b059128561648442942713f435844138ad20a2c209491585be23e23bcc317110115de0318576846b08d4290443b8a8214fc21d858e8c33275c30c89128ec73c946b343759ab234241ba8024879b34241e68024848b086c12242c38aea0b0a24cc52b09311c6e0308762879b0d7c1e646c78ad237ba317c21306b518ae3698cf68c3f070c6d683cb0491186616f8f6288270b7c153c0ef062e0a9a1adc62f05f9072e09f869c838b14dc2c38f78837f06fc4aa81bf0ad207144a5892f0a4633e20e2c1bf0fb2071446d8dbd0daa1b4c34b86611d8e25442bd8a28838b06fc0e585691b420ca467888450a3a372c74489430afa3e3a0e0c5691ef906fe0e58569082215fc0df83130652070448c882105be0a1407782a70c32071426089e90b360fcc50a41c5839607040e289f3037e0ca448c82df0ad20a14189882101de0a9c30f86c71f1507160e581bf0652070448c82df0ad20a14189882101de0a9c30f86c71d0a130c70541c18822071426081c0838b071474281cb0b3206fc1958329062615a47ab86d50da61a5c330835b122a1c6c27e8fc71f510d6e30e856905be0a1420982a709a603bc40e41c18ad206fc0e5832906563d5c36a86970da60714742859906b607020e2c1c5039606fc26384110982166419583290ad23d5c36a86d30d2e18ac0e0c313066e070438dc9151a1621ea315c569039606fc194832b098e3d5c36a86970da6071420884c10b320d6e29d81cb044206fc19483130672)))) (q (q (ReplayFast.packedGroup 6 0x2a4c19d86f302c22f5a356c02f00660cdc19e824883b3147c1e7405d86621ab2008c7190e3e1afc37f80590022017402f83ed0e260f9c38a87171c82076438e850909fa30bc0e787108e2b1c6439085230066261c65287148f0335dc70447518ea21e023b5c16102aa297212bc21304ad1d6e0e789168eaf0eb44e9403589f600d2258c4b102a500d6019803509c11d3e19385a48d7f1afc0198ca48e9b375c67a47378ace105a398c47d082d1cae1fc8e668e53148c4c34725963a3e6c5cc46f994862c4c0ab8afe8dd7162470846bf8d7e1bac37c87810e7e1e442918fad130e1daa37cc6bf0dd606fc35f86eb0df21c9c0a587308df312142b484170e46052c39446d18af613f436846eb8eb61cac3ae86eb0da61b34659872b0eba28ac01780330e4a1cdc37c821713011cde14585230ace084417e82fb1f5a1d5c3a68e85098e1cdc72f874e945700bc0198313063a28ac37c46eb8a46394c3754d938b0e364a650c5671d311afe35f82211dfe0c442b08b53098200d402f8059005e0fb41ea46bf8a76088402d805900ba017c74286bf19413bfe29d822102fa09a419c8d6d0aba3e924b0cd4512c13b76021803f0a3e146c1364ecd81820e6476e83789d3f094413c4e8d9bee15d47784e8982323b32211c423086a159273fc2371b39384e2618d4c86030c0426041d59e1a1a920cec19d0092011c30586010c76075470982df0a0d179e2f381069cf3055c7804ced800e0742104c20919d939a606483ec8bab182c2ea4e6588723cfa6f8c31f087537be04c83ce9bbf05fc2374d81874e0fb26adc1bf09d512462468d450921345e0f98e2e8b7f00ec0f485be9a07150468185a299a705544fa4cbd83fa0762602c29d053e301265acdab18db0e941f64a978aea3f246ad4a0f815e047c0b081908ea306fc3a849f59be216824f8c56712c118262c48405135512d629b85870c11103625a8cb50819279e0198cd293b70e6c7878e22938f0a3450749ab80820114239498184f6090a0a8c1511ed215842b18dee92d70b4c0ea4645808a19124a9c0bd119f15dc1a1486d851a25aa299c59b1cce15447cb42578a66095a40fcddf1b011afe19c8d1687c30eb43af8cbd07c1169e0b08a968b070fe47b844eb93ea13ac4368527103e1afc4c0831f0b4a169c46786bf1302207c18f85828b4f13ac43685270d7e260440f831f18da279c2638b531f5a3a142bc89db12a627c426989c70b4e0fc44d549c798da279c263856d135735344e349178b02245a275c81f0d7e260418f85230b4a1b5434b8e69119e31b44f38d37038e2d4c2c389f11f5a276c2bc8e6509d626aa734c81f0d7e260418f85230b4a160e3668cb31cf10eee2ba83bb1f3912e62ba84050986162425c44138b06104a6d3c1471b4d399629689aa98db1afc4c0881f028e31b433f8e6898db1afc4c089f518da399273ccd5112a539964fa85231cc939d618e8527042218dc36b81470b42153c181434b89f213dc1a58f429a9f15cc7a34257866235440e78d4f04ad34de10b8d369ae715d471281d703f60b02112c293044a0c42654c3610889245e29884ea8d7f1afc48b8dbf119e14bc73a886d1b32147414689f50a4e283c40f89e7064e3e9c4ed89ab051a16641d6875f195219fc2a58d728f070ee41a846bf8f061e0435f8e9f13cd1afe4a989f51cea21b465186d50a4e166473c83f913b615447d688cf0d7e26aa73cc28513ea39d44368ca30da615bc2cc8dc513e239e42c28e4113b539e62cc8e7510da328c2b782851b9d39d673a89f4855315c407782a89a6f14ec69b4e75903e254c6d08917050a0c942b785990f061e0474f89e70b461b5436986cd0d2e34544d5875f13b63eb472088cf13e2371464d83f309f634b44e34e69894e0eb44d5444f889e16822d3c28b0b32171c2d345eb830602040c342bb8aea0b0415d82c6889f34c418142cd889e1a8c1b782cd0bd6041a229c57d0b26163c16684529c7313244b94e039b42216a674cce903b937ce4a4814b12ed37be7ae85ae9baf340c7bc4dd18aaa12926d8c52f1fc11b2e2be86ca9b2f15ec7464d919a8a133a229c45309f60da41fa4d89831e05a2119cd8909a202d405782329b1302e405982329acf0ed465a8d069a8b12140df4cfd86362122655c4771be532a66cc896b041a04fc67e4c6d863e207a5a9c4c71b9928b61098f968cbf197c3434a2b84f60922507c3291cf1281e23b89e285ef0bdc33e49d399f62e3a4c3c3e70c461b3c6554985823e3c0a4bfc5230c451076014802d083925ce6cc851d0b5d25ae194830a92c315ec29184fd1d2d249629184e91cfe33d2473cfdb171d22763f3814b0fad21c67308f788ec31b3c268472f874e3bfa396c4c71a991066730858e86a7261c29189850ace33d44c2876112e615f42b3897f08fa1b4c330858f09f61b5c2dc89250e5e1cb46f78d2d06a625aa20bc3e70a4613343678cf486a711e42b683f10a4633d4369864b0cc2106420b86b901de0d4c27d88e690a310240a947618ec2148c4c3476192fe1d844c347eb8856392a3b0cfad113a25841f389850ec2159c67a86d50da619d430e85430a7e09c427d88511f1a34b44b587eb0d8e24923c5c54d19e91d862978fad1139007e00d801f02a517962f286071c711b16038809c826704cc66e41c188f21af436286790cbe) (q (ReplayFast.packedGroup 6 0x1aae0e7873e85ef1fa429187e10fda159c72f8655082e1f941b48475099233ba159c28d046e1fb415985670fdd0ace11b828d0fd208dc14687ef046e0a347d687e51ace1fb211bc2370ac21aac7d682b305ee209c69686e285ef158411b86ab1f5a0acc5a982f70f6a1b8a17bc59d0ff62064408852d0a460fe41d68e5f1cce29842a582f68f6b08dc696465587ce14b41d683db0caa33da159cd2d05651aae2b085631ade1f4c2648e410b5e14a43da87d10fba1f643ed85670a4613f42bd8f790d5633fc74747b5866239543da87af0f721edc29184fd05f6239e3558f788fa7158411b8d2d05660cc437187b8846f08dc2b085630aba1f4c2648e4111ce33bc23983a90262127a473c39d05923d3a3e9c2b30dc6201c3fd84eb10221ca441346e38296200c3ff87f108fa1cdc40442b38fa21f743ea87d305663a743ed42b38fa214dc74284c711ce1f5a111c28f052215745498ea50a42088c5894237994a136c2b08ca50406158c15c82b3055e0a3c148828d0aba111422183a90dc6142429b8e411d0a12741358e33098e3f9c0988d810686060411b8d7f95260f3a3a6c5230e991ece72f87b29aef0f9c25c46e380aa00fc021805100a61b9c25a83310dc61b041324d6f8fbe0cc43dd4d6788fa105c3f0478382a61e0c0124d618dd20c7437a4cd9855a33626acc3f91ade1d7a6a1c4fd1b2d34fe6b081068d7f2a4c67141398272032435f4d3b89fa0c2a68fc5751f95048e091812702522c42688c42709812e462cc8e5083fb38940fe8aa69603019c7984a6396022e440b08a628033006c00c41db8352076a5e6cacb179a09445e84cf9850e33e2684c27104ad2c560ad8157162917ae05f806c852f17ac0a9401980320a5a67cc2851245338602181fd00d91d56143875497af03a42b28d9502a52c7e297852d0a5622aa550c16702ca2c7a117cb4918ce2a840b38b4918ce30241178ce08b4f169c53a8bdf02ce2c522d3c5a702c62f5a54eca9d168605845f34ce185461e52490c06500d60a02471cef31dee054a3aac8e3050a2482318c6310cf2051c79b84a50a2e1d5266fc50f0a9a128a601cc0318960a7c59e45a78b4e2cf265fc4051f9919ae6be84fd0a9a19aa1ddc3b907751b3e26886cf0b4932b61648fa2889739ac33e42bb857615d403382011de233aa185c57d19fe19846f084e70896163a0a4c29502920c2a64bc39d0a1130be0128227029a0c32603cb43053e301a605cc4d18c20b3c6114bd7962a0594522457f85be15fc2c94b838a5e16f2220cddd088106ae10c81aa846f3ba411b8e48842f085c7ab4aa785820a3c0eb475d8a5a0f9c55345e786521d722f2c67d0d0234e42a9400783ca17942e9809d000a001c2f344558ac21152117caa1045e3022277c4ef19912a9e2668fab0a7d1e260cd819900d91e1e0658eb706ca0fb22b8c52119c6089c7c280248aaf1c4c2b885568e772a9c54584e51561155e1f885568c5715b4315873a8eff0314140462b8c9618aa20ec41d0f111d562aa83028e770fcc20d441d8f0e1dfc2b385230e7633dc36a86d30cea192c7bc84fb1a5a1d546a2841c9703046c16889870bd2336a362c2530d8919660ee81df00d6008c1bc44b98b020db429883ad07f219641ed400d801a12e21ddc00d077519160068644881b00342064b45801a359a1bac00d06e90f3600683cc87ef00341fb44c5801a1312597c00d1a852c4e0068f248b3f00342cf44b3801a12ca57fc00d197d06de00681b695d300346cf4add801a374a56ac00d1c012ade0068d5884fb003413e4a97801a34fa549c00d1a1129760068d109487003464b4a2d801a337a515c00d19c10096006802480db0034036484b9096216c18f879a8e3b382438e86ba93a700341d28d3a930f046c0834953817e254a4c0c5891c7124960558e9e8f23035c7444785826e3a323aec28d152d11562b984548ea3166c51647458ada33e21a5c51b06951cfe2b3892488270cc420942a78ae20a9a375c1e31d95130e26186ea8d8b02a451c40a7814e1b12160c57505810b1e2ba82c68c13130c30445538b3a154a30cc5990c311cbe28d8da28e4f166c6e747239a8a3dca390c57519590a9e14382a68e3f166c7cb471d8ad639b238cc02d1afd1c5e2ba8e728e2b08f479547138ae237d230bc1e50c2e3a7a388c127024a164a387c44d1e251bfe5c083d917050b162ba82c48df7055477046f387a60f441cf80c107d91afe006872e884704dc2118e8c8d5b0db4707469580ca018c284462189ce1a541ed42d78ace15bc68f4247815e39e20e2c6610c4215fc16f8e0905ae13ec0e242318bd2042a02fc25304a230a202dcadd15aa093c574405984f6376c13285391e5100d6292820f04e208c2010c01d0042054a019c08102a605f46a640318442099a017c2d11db1004628e8246801b00342ba8fa4801b00bc008800d0f2215bc291803500610036017800d006a1ab2006c05900be0fb435f805b0066148c292870f0f0a1bec65283e7001a1d7424f8d4518151ab6008856b005e00c43c28f790d5619847048726806300cc67a86d50cea3de46528750805f00443a2873f0ade148c67a86d30cc200d47048722801b003402c86bf01460044018802f00661ab455b86f304922cfc19e829b166d1bce19c8b4504a62cba356c01105460a7c3568c4d005e) (ReplayFast.packedGroup 6 0x35fa51fcb5502c22ac2357c6af17a528d62d580e28ed709ac63680031642375c1b383d5085a107c6688d8f19491c6652887191615185630a876b02ae28fa38cc16114d51be60aa816114cd1ba651a8ab88d5f2a440b08b3285672a4c1598cee8c3f2fc46348165155117660b28a908b9728ec61e459784aa304a271c15d173110be758818283b733240ed82c0800f0b4c00343bd826e388211dc53b1f8508d614782c4812700b40138a8c8007000c24b408599862c240ab8a4c8007021421580030a6e2b1a001c08500060f14216842b0476138a001c0850b2e000c0498d87083e10b46688537085609ec1de823509c50ef67bd8ce7034a3cea058cb1b02ce29ea049c0030c3e165a047c6af0dd21be452c8af6800702142cb8d87093a04f408a8e33164214dc25a8587085610b4217841104560ce41958e8509c606e411c8d9f077a339c05884f91526033c73d824b011e000c0c885f50b961764301809301e6291c525838b06b1000e52482790c2a07c40018bbf0e322ef230ac76b15f509e652f816115f9000e0018b050e322c0a001c76b02c209e453286150716000a524c15502ae291c5248a41192228fa047ca6f14ee29e40ad808f1c3929e65c58b93171a32445ca4a77961e2c645888c91162d29be53b8a7914e229bc648c1f10e3132360b1816514952f0618b8325124d2e6e63683ce964301ac71e4a5182aa055c5284af58a3a347c1214ac79c7e357a2cbc59700d232322cbc085085610b47a7442388460ac42cb4aa3840e17aa540c16514d129f65f28a7d02be2e622a2ca5702c22bd2284c7c710420c643f44421904e1fb418c87ca810f2ff45e9853d17e1017e02f805a810b021428485ab01ba021c646813d02760d0a06ec5730866037427140878a1202142d685ab098e34b413d8d5d068215cc2a28053026206046d180e9010e3aac210461f9b0e2a02284c61f086a10cc6af8ea709c60ea4284858701bb04dc06e8e2708452a067198ecf0939187e1b38aa28b2b14f4635442194ba32a211fc421047e2c72210cf7702ca058c526423f8c3e29f2042c4210b56021421a8137065a35a2042c085047e32921a6cbf10b2a2f0208bcac7022d08e607484c71fcd085e09880e281672c84540815b173502162108dd71b0e127403385ab0b5a0cec19c8c911b9e06042b9834d07ea13e410b823909b6148404280b2842f085c1214dd79c7e34b26e9c39b06f9373e19584c71b4715cc7d84d9f847214826cbc15b14f5165e09b8d6888833a1429d8ff288433a1471f84210866357a210ce851c7e11042108d5e8b2b05545a5444186761654742826b088212740338131193e332469b8fc28b2b09ac2ac8dcd19223f0a2a4c5950a92165a51ac1611469365677d8186995315cc65480249ae30f9c4994d6f852a009260cc95507ce24d25b6cb6d18960b5460c4d679d0a1422690c33105b1082e77a8d010415340e014811f1a4933be0128a5d06a132061c7838919012bce08f812515e52cde08f8125166d32460988c8d8a8a12741d08d5e986b01e40c24c1d82623bea60dc5231d0636ea5e8c8af1186235425c88ca95a700f401d803715a52bc61d48d20954715cc742844507fa38fc26e40b38ae63d3c0dc8445096a2972058c0b30161045e08b8af102362c420f4c1e103ba07a2546caa3151902ce05a80b2816302cc05c80b114f507160e2863296df08041794b6997a22dbc1678b6897a30b4416a8c1a95670b4416a8c1c80f302ec03c8ab28a8f02d42a34b3b9d0a2cb629d8d70954b2a942a34acb8b123a145654ac7823e2b1a565c2c908e52a9605c8aca95472a9429e8aa295e72cb429e8b3a8c5318a431e4adb808607e403647d38996311a176c7d308dd04860fa82ec822f048408f811716bd17ae01f85ea951f06f417782be840b07fc10282be816702cc05780b7151d02ce53780b317a12b1e092811915e5139627288aa8a8f38145638ada8a8b0ea424e450b8a8e142c2a24c1f8a46159c681408f80e6023a0d1c03f0106068c52e4c1783762972565c0ab1595303e28484b500d92ffe0ed8cc9058d2e0e2c58cc89703047c0c84377991a132c648434d9b160ddc1a6844495673734051427384e63492176c39505d929ce1278253156528ee06b8b8083d328ec0f481f303ca307a0f4ca3b181e07a461a4a3b83ce07d40f88c1691470a741518bfe8fcb06446a4809c8fa705ec23447b584b63b52004c1ed05a23b7c31286270bc217fc00481068bd3045c168802f0bd20b9a3d6cb8f10b11abe37481650d5d1cc64c889291326342c45146f982ba057c51d46e994e61be2003c251000d19de23e86770ebd15360a587f08a97084c5c14223851a088c3f742b386ba0092111c28d0fd2088c3d6828d0f9e08dc14782b30a6e0d4c0ef81cf0b5a30aa159c28d05661f9c11187ad051e15842d7854b0f321f842a6875f09921f922a6c7ad0f9e19f434b8dc709f6326c1a98f3b0fda0da42b386548a971f9c3f085358a4e083c2cc83ad0a6a152c28c867d0daa29842a68dca8a9715442a58e9284470a3415987e70a763eb43f087e5075a1a7c33f86d704461e646e585670fd9088e14686e90386088a159c28d0fc20acc7e387e50fd21fb417bc5670e610ace3d6828d0f6a1f3a11bc28d046e1f3c15987ad0fde0bdc3f387b5898e3a143f686e386a6))) (q (ReplayFast.packedGroup 6 0x51c258890511b615f41fc8e9b05163702258c6cd1966345467c8dc288271424486894b09620b7c5c841c59306246446889550be2104c6a58331038a354245ecbbd028e2e5c22788bd0a2e3a6a5dec8c51aa2252a5cbc2131aa2113c5cac14712952e4e482890d1cbe23ca5c8c5670b461b4c152c61d16aa0a92599c9711666257a209c98311a227cc2098954971b14bc29588cc971716642ce8982971319842b584fd1c120c2c4a146198b0a18625bfc3ad19f61d7a2c1c9dd13d2160c4d64b71880236ba5b5c4ad0b452d8e1b38d4e96bf0db422d4b55835a32925a6c2870ad60bfe2ce82fe969727444f28a1313412cde4548d51125d2cce72f89789657071c48b4b2589fa307a58ec56f17212c562cc856d07e236e433844ad8ada12b225bc301096d29c629d803084f309e45384b11995e21b41914aa18ac2038a54ec283060629d669c86d91cb1298e6038c52948b298c58a8a7502aa2912538cb1114e2056c5c64a7f95562d340b08bf2949f2a745508a7f02c6293a58dcd9503092c6662b8b1916fd28c636d816114612c661698c2a800f02ac0034b1784a6095460a4b0f8b020db46ac4b0b931612144ce4b0783f62ffc1794b05873a387c670408b844e022a503cb05090a281a582cf4d139d261e4c9847d1315240e488847d12050e8e1d18ce0906b0b444c34323960a20d419141959a920652533c07b14cd20d65828325064e20d2520cb07109f2904193831f109d2906437831b130523960ef805a8a1314245208509063e0c944724b0790423c6c3d143238f8e0c8c3d14b0590de20841908918960715bc143844e95fb11dc40847ff8ffe201a08ec11d15f91ffe23e87fe95eb031c57a4afd82522d7a57dc12502322dc257bc23719d52bd66ce8e2c8f2302dc3c84af3867a317a18ac7ef0f9a0c543d44ac780d22b1a569c5230a4a1ea2563c06107d92b061d38e3a86ef0ddc5fe473b804e1cec20e41218252048255ec11b16c52ae655c848508ee230255cc8b908fa22c242fc85f063625ba55ac39f07320d420dac1b505812ac60a5895690630c9c41847bf863a0c8c3df4aa998f231d42658bea8ef31eec3bc88a08ecb0fe43b289b68cbf197c2664a8d951a2fea10cc21900492a3664584cb191d29ce7258fb08a8b15145b246e98dd22b32519ca8b165605845e74a319466093c1298a3094672a34519481f903e093c1298abc903f2b041288ba08db729cc5948251156917c64aa82df12310fce1f986da8bdb169466f85a2895b15bc47d4169850e05a42f685f119661b6440f43b7876e028a1dec51b07a2392c21584c0870b148c7918e58810f0ce404341d5870a0752043c3bd010e2aa455883a91e5e12b40338d6695530ef45548ab19c820f52554c0871cee1302525c34507060dc2270c5cf09810ef61de8d2d19690ef604385891552115c22e81310b5e2abc72583bd00f613842168dd5149513865578dab199e1382557c42b1f7d2aa62648589155201e419d81869553021c2c485af1c9610ac565840509812a3e06b8ec894f7356c4014a499b6629ea3aac59b1f4112c614c87548113022425849f58a4a36c2492c5231ef108a60f2892483c7078c70c4083810608a24b0c39319011fae1968a8e8c430ecc7ee400d8c12003230bc4c702a10b362aa82cc8c1f14bc30744538aaa114a2d4c03b0c2d151e2b78cd288b714c431044458ad2258221ac56f13e90fde2ba83f6810f0cdc0434423830e3d540708024877b0cec7d3853b1daa0ef2043c445010e10d47d385a90845111655480878676021c22284c90306043c79780e71916312429e8c94888b021c1dec18108ba0612130c5591f7503362788658810f021c0be8179010203341fe85891b9a3a1456580a30d2a357a073c0c118d90336043808102fa16246e68dab0145021e19d8087026e33741de85750562024e1fe8fcc810f3f3c0438573010e024c1fe8445019a039c21840cd810e2abc066809309921fac2d741e987360de2043c0870127116c2308186810f1acc5578547099237347428dab0e36127c797806b07020e840f484e103ba333c5698a490126021c1308d24955f32d4554c3fd150117ce2f98b80954b0b441678b6a951b09445434a818ae63932130caf3166d08a613082288bd307c42f440f3823e03ca271ca8109c62c740ac8b0889c72a040b184e295032d045f281551769165661f859518e529f65578bc502ae2fea53dce2503be0a3c1604a7996822ce414d8b248353010c0d482b294931abc51f853d1492021a53bcb13065e08946b740f9829221b407c4a6f8036069c6654a6b995e36741864a6781b6054a532c0c918d9297e1d486c0949735342168f809483260c18b8918947f28fc5fe427984f2055c0aa8a408df3292c58386f9172d292e52f86f902ae292a52fcd971635296628e824315ea3bd230ac615171129461b383ce82bb056c0ae8a9a8fd71fac39745478a8e2a92392c23d09c1165e0f38c26810b3ac40c0405f810a1c9202dc05f00b6165c6204a499696058455445d9987a17645e940078236001a523c3b707a11dae1db808a8007000c24b43d595e2329203fce251949000e1ea800304d6026400e801b1dfa01fc79d8dd680ff14ec03f441f94fa107c54d81571769107e0ac8a8087ab375c1b384b50ed615d41358c6d07aa107c6688291051e) (q (ReplayFast.packedGroup 6 0x70674284c71aaa25f44f782870382270c2608478838315ac1f38d350d12198473086ca80ff0c2c0e0875f0cfa19ec32d864b0e2601fc04dc3ad0a5a0f9c33b83db06da27da03fc5870a6e19d432d83ad0a5a0f9c33b83db07ba273c1b4809b07ea13e427d850b04de184403f41c18c2e27bc30b83e708fa15ac4a78e6f0afd067e1858143038236f43668d150ebe1b5c2dc86d50cea0c942b7852d0a460f9c49284170a8634d4367847b08fe07cc0c7877d0ef6067c2e0863b0a0d07066de86d30c961c4c36b85b90daa0c942b784c71d0a19d4296852307ce249420b85431a6a1b3c23d847f03e6063c0e0819f84de1a5c32d836d122e067c1ef803b038e174c04d82510b86099438541c18e5a272a0cfc6970cb60db448b83db07be0ebc775414382860c2c0cf89a707f207044b28317028e3b0c4d9857d1699070618589b308fa15ac2be819f134e166c00182cd132a130438980ef0cce070435c8f63145e19741f98d4107121b44244866507620a22166c47d0afa0b3433d8ec305cb04fc1128caf16c50b362b586610831067e26386171d0a25944d889b30b3a0a1c269857b0aae1cb44ca414382860c2c6de86d30c961c4c3668d150cc219a4192856f059a0b940cf89630afa11f41eb8e0f13e2144e27d836907ea0d4a166cdbd0da6192c38984c71d0a1cb44c9898713e226420a1c30b0c2e36f4369864b0e261b3468a86610cd2148c17283f90d3e3b0c289813f028618646578225059a15f449942cd9a2a1a7c1d8851307f215bc2cc85c716c615bc4c9898707ae0b342c942e5931a26942be847d1cc20f5a166c9f10a060b94166476588fa247a3aac4fb12491c7613883848cbf197c38946678e26199c65b463591be21fc31a88e88ddb262443988d712b234244fb46b587f21c9a34ec47d13e11a0e4938d7b12dd150619283170ef22f044c4854106a518de2b5857e8c6b0c7c53a8d508be3247c193883689cf0c7c418428985120b32258c4e709610f8619083e111d50c861908317064a21522e2c18f1d7d164612986ae8b072f4c5d381571521154e59c8bdb02c22a521fdc4fd07f515062b58d788a2f278c16f89488a13159c2b7890889cf0c941938832841b166c298820c8963242c190886488f303bc23c44a984fe233a252c941136a052c4ea44a3829624b223cc4791a8227fc6fb8a2e8903273c45d893f08762732209c9e31be626f21f4c14717710f8618b831b10710f5e2b3858e842b04bc071420d86da134c1fc8a6107c22dfc33e809b041a1a5c595826c83a3134c2cc85230ace13f42bd85a3183e1b5436986970cea198427484e70a7e3e2c2c781e506d60fa41eb81290b8214642e2860b042608540a581d087cb159c67b430b82820c2c40687f70c2e20541d683f910420f9440e84eb1426159c34986790b6e104a1f2c8210a461fdc30b8815075a0fe437685870e8a200c275857d0ace0bfc3e387d905be0f9433d86d3082712a42d1813f16210f963308e610b210c2e0a0830b101a2084291881d0fee13ac53d856714261a4c2db85a10a12329c520430b82821fdc4108e85098e2054291880d07f213ac2b38e92833f051c0a2850f094d050627581bf0282185c0cf89b713923cd44df85671cbe263a0cfc4eb0282067c18589f309fa0f946d0886f12aa36fc46883fb9a161a0c4fa43e589d613f4269861713d2166c4ee83f912321c744aa430b833e13ac0a0861707c90b2e7c582cb06150f96291856707ca2e4c6d085991b3236fc1068b8d07f633dc36a86d30d2e198431a84131f1613a43aa82cb09610fee5c689e510ce231427e832704e2307a1f2cdbd0daa1b4c34b86610c6a104c27e8e08833f13ac0a086170b0e12d417f819f13ba27a44d6891912aa1d7c763867a85ff36645748f90833f148c2b38b931b7a1b4c36686611a2a0bfc0cf8ec112850bfe760894a833f0fe4251875f0a2623cc30c892e8283050427581bf12d226dc4e4831f0ace168c36a86cd0d2e3454659819f137e051c3b284a91272145c347419f89d606fc2638e85138a284c4c7414185fe1cb40a0898313d2051c4aa83e5109e067c30d88d0833f067c34e43e593d2051c1f288d113d2051c4d685830a5a0eb433e86811a72154c30d886e87cb35440cfc6370cfe160a0a0c72d09d6159c2f8824b0a46050418f8b32828313ac291856717162ccc29184eb0ace168436686d30daa05040a2c5a10d9a34540a384a7094a145c2aa844e828332cc330867513a21dd43bb894b134215f4145852d1cc2150429f858f0b2202e40f883e509023afc2da82110d1e0bf40a28141059e0fec2d88b55033d0fee26a83fb0d6917c627585670e5a17c418f897112f2148c72f895e8be322f44b889790a4617c245ec4eb0ace148c2d086cd1a2a32cc45e8bbd0516250c3af8b368c6b148c2b38b4b13b2397c4d440eb81ee03aa307c6350a6e183a258c9991a7626a2209c943125e284c4a842ff85fe241417f88db05fe14242098b6b09d606fc47d89bf028e12c2209cb8b082624167a884ea91b7356c4b44413882612b66ad88fa882712b42638cf91d0a13ac0df89c50b4614ac5c486d285ff1cb42758509082627744c1891913d238341fc8d4b0ad6051c17f858288271cb42848523082625c44bc85f18e56257a209c5090e5a13ac2b385a30d9a34543698b8b0826) (ReplayFast.packedGroup 6 0x29434a8553033e18f40ee873b1e5a28fa091c01f02a6077c03d8f59146608fc7058b470e5e32d401d833706720b240528695033e154c357873b147e0e5409182cf0b1a0baa218c3390656016c78a806303b9106655b8025079a2ad471d436b847e2d1c37483390b210c4636a86cd0d2e32cc7ea83530af63fa2100c0770992353403b801909923eb438d8e4104020c441f98cdd010e0daa1f9c0770b1213240c181851d6601e402f431180ee13247aa8fad0e3639042c4831119ba0dac11f807b00f2061c359811102a63aac159431180ee13240c18eb309c5080603b83fd003239042c4820106720fcc0888eb308320c442b98dd48623162426485af0a3a061418880790aba10b407383bc885b0ff450a8fa288330ff42c484c90b5e3eb4197842d08320612216c3fd0b1201e452c8565085a10dc7d18ecd1c950fce1fe8589099211b40c18187085a03a46ea8032840301dc1fe8589099216bc28e80191eaa3eb438d8e4104023aac1868149029a0c241598cdd0aba0b2422189db0d66254c7e1420180ee0ff42c484c900323eb4100834309ea3acc1f984198ae62f5a100c07707fa162426485af0a3a3eb438d8019067a0bcc2bb8e3104023f0c75983f317ae3be421b8e4a87e730d404743ef90f621e443a887f193a21da1eacac917be09545e442a19c823eb42c484c91f8601946d58fb884173acc75e846c821b162423684c310a103fe08080ff1bee043200cc0771f5a162426482a11c821c6c0cd8341067600641d8820b080a39dc0b683ee841701dc7d684c1041605bc02d81df1d56007a105c0770b1213242d78fad041605cc02d853903be29bc39743b190f6220443a887f10fa0b5c144420b80ee162426485af0a36062403c86f2803301dc2c484c90b5e147419d834103363eb438d8e41076205b40888eb3061a006419d80770b1213242d7851d1c823eb438d819b067e0d041d8816d061a04441fe89ab07e6124c21683d50f12082c7e643f38b120ff46b543b180ee0ff42c484c90b5e147477383b108da2b2c18486450aba3a9a150c0771f5a16242648e410b5e147428d833f06820cec150816d02223acc0b98d07061a15041f984c118a231945a08c3d15ce2ed407782531da60b7c44243f380ee39042c484c90b5e1474186819b07e600661b58a650a3a38d47b2801908610fce03b83fd0b1213242d7851d061a146c683819b07e6299421683bd1f9a006600c8ef519950fce03b858909920ff47d6871b1ad50a8619d833f00ee13242c485af0a3a390415083090aba158c2368acb08e60e6c7a742a1833601dc2648fad0e3639042c4854107623b4415084c1080a0fbe26183d788e60f0e6da8644854331446328b7b16820b4407782a1127624e449e8929051224fa1d8c589099216bc28d8e411f5a0ff4773846d07360de400e8663014610b40c48f1900410dae1fe8cad087d0d966088ad8864b031473f8e4882b7056c5a0431797ee2b341298ab885ef032455a83ec85cb0f0c21f42dd99fe143c47342cd9b020d92154c8fd06a6052c46e42a787ce34d2152c6610da1067e5a78bf702c22ab203fc477130d01de185807700fe23bc485819f120e2424284828989fa1d320cfce85098e14240cf865519ee0da436a83f50cea1d5203fc077061601fc47c8289123a16041b682a512261d946ac42a591f224741b684c7123e000c23e84fd190e38dc64942899d0a131c48f891303830f9c33b407f80ee0c2c03f81c105121d7c33e865b075a14b41f3867707b60db448d42898e52067c17b872d11fd070629b84b51d0a131c0cf875f0cfe1b5c29183e71cb2394c33b83130be20a24474419f9222240c39b414398d6132c5f3407f80ee01fa04dc6cb19421af4287870680ff0c2c03f88f50d3a23da03fce85098e23dc478857d0ace11f429183f919ee328436984fb0cd2245203bc07f01360c2c03b814313ae067c4f089e30af614c41d6877107ce13f422d836b038225dc18b81470c6236a42f286570d0e1a4c35483dd099a1344274850b0916063c2d441c187ce278c27e856b1292145c7048f6f1e961b0c46181c70cea14ec110826704de142a0cfc30b0286275c4f18c9d137a07044bb8287062e36a428b819e838314dc0e08773062612c4144ceab02921afa0e0c949050a0c2c28b814313ae278c64e89bd033e0b9475d419f8ad60a9433d41438c2e1cb4209407780fe026c1858143075a0c942b785990a5a148c6de83e70caa105c73386cf0daa1b3460d83850aa215540c7818d0cb619d468a81f30a320f7475d824d00ee02742a385d30b1a1da47174143864a15bc29683e7183613ec0a189d5082e34b43914143864a14b41f38c1b098e3a140a184fd128e185c192852d07ce306c27e8975050e13fc263838503e636f436b85ef0d9a32cc369861d0ade16646a88dc507de1cb414387690eda26ec25b80ef054e0aa409f816b1b120b741168ebe8287277c4a2861706a6052c39689b881370c2c4cf899d064a37b436986610ade24ac4ce857f1c123984585407f8286067c185807f03821d7c33e865b01361d7c68a86850d0234e433e86750cb60eb429683e71a6a0f6c4c48369062e0fd46d384fb0a223de20e0c07f0616070418583e7059a0a244f789ed0ad611f46be42cd88ee197a144c30b051215ac23e8d7d1a4e2732144c72d139d))))) (q (q (q (ReplayFast.packedGroup 6 0x33aa1e0c52f0e390e5e0408f2686cb1f442a687e084771eec3d887b704761eaa1a6c933135e073c456434587fa3e8a190c58116bd0c5e291856702890c461a2837085f727d401acf610069051618f814485cb24ac4ce899b0ace0bea165c31f064e214a011c01d00460ee452142898f7e1e6418c879484f33aac617426b93120c6c4394269904a0fec3dd423b8ace33dc36986610b3214ac27e82cb0e7d03fe2ae856101fe34ba11accf70ada159c40341238aba048a10bc54f08a5075e2118184835f02a43f241a98b5a08ea0d1c0cb074a167a08bc0cf022503d620a80f481670adc1a140098676006405982b1001200642ba826a80130ce408b801901660af415a84ab0532132475881811dd200220cfc567051100262c18f67078210fc08d8a3b173229a45ce822d0011045e00c80b30652036c26385ad1fcd02ce19c80b30346067c05984ab0032132419481a303523ba40c081410aea3d7c2d685ab15ea09a41a6821715520b9408b41a9898e00642ba85ab0415067e2d68e48822f0e5c18b40b3866e0ce405940e384aa220a059c019033e131c26084c9034616b42d584671d2a18540718181022e099c05080b3182e347a059c019058a0a440d481c5066602ca071c0190aea05fc071876b026232940dd8478822f09e452282990302045c0eb831106ca093c0d786290669075e2ba8e25046a0aa416283f50ac60a3c19084431642075a233c5ab0b5a006419485750471067e0d1805f02fa05ec26483370672154c3748b470d5e094c2d684ad04d215140cf82d109cd08d671282351b0510a62ba8aa0834712ac0d18d9d00c23ba400c8575085206042648a348853006419484c2855f119c75841a3885200642ba81a3056209ae13585ab0ac9068e19b80190852131c26083290a12068c1578ca4834716ac26384c90982147c00c8575058a15940d1842503020f3c56380e28a13130c00c44298a3e006419484c300be0ac42d585091dae10a41e945098a3e1bcc0c044c38a3a15d426144f382ae2a2a261c5ab047108c61188cda89570cb400c407f80fe2c2a135c4ab1a21021e043826a86cb0d9416882cf14a62d5c0ab8b5c86cb130c1698a871796055c5d040b386ca02ca273c88f110e11f444544c396c229540ab8b588963303414f8b4e85e701a403582f2823b047457d8abd17b112b6043800288f3297425643658a7a1be20a8c15106c911ae1fe8ee70c8a11b21f9c253049e11e2105c0e91f050536105814d1d560c242b083f2841711ac022820a893312645b68b7505a630821f7cb3f153205845f1426187de0f0c13044ad86ce3c2a237c86904e22322059c71901650c3e0fa859684170c3c23740ff81fe082a24ccb6d05a20b3c5b3448989e232f2240cd2b18c911ee5598aa516e510f61fe846b07de11b4514843c88f328c4562446f88da0fbc2b18adc88b731445d5815f152910fe5b28a5702ae2d6a07fc3fd01fd10de1fe846e82a3093c0a84169989605a461b4435984230dc1288ae08287050c63744319b0638945374419950a2c9c0b08bc886230c4453643f388d6011456a43ef8ab2156c236415b9536056c5da43e19bbe11a21e0cbbb076f2fac0ab8a9e87632ab40ab8bf6872f132c5a7815517850dae6b68da505010c861e0832086672c14278869486430d1c1cb84f306f10c461888a3d02ae2be2188c16102aa296a16bcbef0b1a2fd2150c2c905420f3c0328d568553077c0ee801b00c6028a152c3e10642139a08ec12702390a861db83ce8487389429c8610840300ec01b8ad0838b030466a40b1991a02c20d2cac71c620bca0b5c8a316460a6c59a416995c22dd40038c2082a3094c5684123834a3d1a077c1a114dd01de010837907320b245394019803201dc7d684c91c8203bc10084ad02d2054409182a9076205ac4708d7b120105ae25682d7088a0a24476416980ee12b47208fad09820fbc1f9813f02d205ac470878d120105ae16b8cf70daa1b3434b8d1502d6111468588d882d723d475d890e82d323dc48f88ff12223aec679897e824718d448f40ef80ee162426485af0a52390400c8fad040203fc1508123080a3f3c0a88e770a8204fc0bc816902d6090c1e480ef0672021c73e83690cb20c42077c541066607141b5848101de052c60c8b3e8487150473b813f0b1203fc2d785290a3a0a9419c832f010e090c73e853906d20c461888dbd038a0dac24080ef1a8a1b6c59842a58a82169c19981c506d60a1c2408fd3066218cc152895686d71a0c1a943338ad636f429186d50da61b3433a8661196612647ea835282d714a42758333010e39f41648659083236f40b5808d06d60f8c7254419939e26244ac89f701de0cc40e78b2886d7148c1c28a310d9d0cce527808d02d636f44e7898912b203bc1988b3c82d71b3436b8cb30bde3f540b580ef12d905a60b4856b05d636f436a86d30d2e18743308d43111a1b1c45b42eb917622440a588a082d313ac46b88b9111e234c456870d113e1c2c6de852301de0a141f38eb9160610d40b483850a0213fc10881250b89048e03b801904020a8426083f302f20444264858901fe16bc28d8f551c823eb4091814d05d60dac218833285d7130428d82eb06660cac0438f5b151a13ac0df88b486673aac20c42eb85ea08fc5a386e91c1638d43978337010e0ccc01b82c91c62) (ReplayFast.packedGroup 6 0x8ec7b7881d0a8e3a1229fc32b1ada347402c856102fa3732191c7d909d62084191823b1b7e1f1c65186d30cc214fc70443238fb213ac53d83fb103a0c8c1468e91061515262c382fe8647208427582710a5e08ac1918c1f0a7f13ec29f454389f634b440241bf8a5a159c2918e810ace13ec0df83f506d2195429fcd2d14f506fe27e84fb1a5a201464e81be839b203440988110ace148c3f9853f101619540cf8cf706d2203c36a83f50cea073229fc8110ace105c693837e898b148c67b8e930daa15443a84279829209e210ec59b0ead06262cd83ad0439002e00585da817b06240c180bd014512d620182950ac91216450889b113e121444b847d09891216450889f096a225444d8485098b159c20b8892896b226c291889f0ace384c44c8cf50daa19d444984b38ace19540cf8513124906de3f38b8f0fc1025604a81b688f31c2430a437f8a9e0dfc3ff4045808a2f72212c3e71a7a36a217ec9371386270421282fd11651096291842512ce16ec40042fd9f5a0bf2212c801138200646cc8feb05f9103e6df801885fb10ec391898d0e6e270a10cc28b05f9026e2b3809a8027004c10c440d8026179a1fbc0130a8509e600982788347004c0d14139802604e217fc01305fd0fae0098a768567004c15943cf80261afa1e6c0130f050eee00985708757004c4e94209802608221bbc01307750dd6009840c86b3004c5a2434d80260dd2172c01307990b8e00983f685b3004c26242a78026167a13ec0131dc909de00984b284db004c57f41b7802606da0b4c0131a5103de0098ab68133004c13e406d80262a5a02bc013152501560098a5c804b004c0124053802601b2028c7d3188901162a98c58808731ec2658c768083004c21c80f71afd00fe2ba8589197e37a426040179d0a006400b803f008222bc49a89b304b20fec70189648083005c01f80410086257c49788a91be213aa021c52300a227c423e80430b120112028c8ad126616ec4b140458a462c7c2b3844519ea1b5436986970cc21cc41fe8d42808300641948da1130229240a08041008722944ce86ab1255010634e834d10b20c9c612403f803226c44558931135e148c2dd856706a633d430b886d13021b344d1813f133634547614017803237346df8fad0abe15e41858017136224c44cd89af06a6148c14585671ca6052c35a89911a9a268a00bc0031b7e005c49a89b3133e259401f861b10b500fe0a5899508fa13f43a387430a56149401f86a70d763db429f854904ea09dc1f582e3009e0d9c31f8359190500fe108831b0a4a167468a8cb31e3e3b1434783ab1fc6269a00bc4d31b7e148c00b8933133a258c1458e53162a1b344c98d151d8a35344d240178a46159c39f89f119ea071c23e86d31a6e0b944ae892b10ae0a2c16c40138c120c2c3048003002e1dcc0098748802f12d430482a70ede182425a82a70c12000c3a08013802618cc022803f00820f9c30e8556802b0f9c367401384da00640298051008600fc020805500ae004c19d817106820cfc436826502d2303c6e3826d08f21bdc1938732802709b400c84c700a6014401f804100aa015c0c088e3065209b400c85ab00a2014c02a84c700ae010401f818111c6182400b80151f22103c3188da10502004c04c828d0c660c241e785d90c3e09b430481410c66014c028805500ae1274607853d06ed0f3e28f8633084a0f3a304c4c90c1209b402980510032015402b8ea11302238a12fce8304bd0c0e0a383028c67014402b83ec8c633b7468d42a78ace33dc36b85b9054e1d9c0cf8738854f11f415389f10e7918763878c8484db1bd437884b50dde14ac021803f0c3a1b9469b853b04ca09b4370826f04423584592461d8de212d437786ab0dcd186658685a48c2b14b47a0425784ae208a2f8ca4909310a5e14b8182843308646d645ef9efa168a2f3c575162615922ddc31f1efa394a16cc211063a29d417e425985160cc4109852f1fee13f468581cf027e0b6434c81030b7609640c445d58a46159c64c8cf70daa1b3434b8d150baa1f54685880e87830c9c1e045d58b8e3b0c23e881709fa114a2e3c8191d8620422e2cc7d1866093c62445c3953e2a441278a8a86ff351457e4023808a008c1bf44718a560f9c35b84708b8300643e545bd955e13721b0c3991c7508661b082188b53148c2b3831f0c5d15fe06c857f0225166616981191c0d165e00c823a8b27049c6664591853200622bfc46108ae03f22bdc3a719c1155e37f8aba8aa7132c62e42a58ba21724676809c820f035c16a810685130a94144446783f2119a2a7c4eb0a9b06fc21d454789920c2a21dc8030876151c4b4443b939224e4275830b1f5a390445a89c51e6610ea2a3c14109d606fc3a985890bce006453d4545815202dc1ee4543880a0eec6834541838e09bc5384303863e33041088e75060619fc6e8451980122f12288c8230fb6052c402450f8cfe16e43368ec3099e13343c886a281bb358c06e8a808a130f9c658423b9d161ec472a87b90f76148c11d8e850f5e131c3d944e78a46397a261cc4d176230e451d8b768597158c2138cea82d3010c0b484990e0105a60a8833f02d109ae165826a88f30c7c18d86fc88cf389455343158baa029a10ec52d0b79086610e821885130a2418a44538ace3a5a21fc94f13de052c4be44239d62)) (q (ReplayFast.packedGroup 6 0x17843248601000228040028a1f005e27f409b802d014a02d405b811f008e283450e8a0b1406068c2cc8a10805b00bc4fe802d0c7e001450f8001140200e4025804f00c228340f881e503e607ac5088a0b144a282451582b70aed01860008a010072012c31f802d009e07840028a1f005e27f409b86030756287403089fb0bd60ea451285bf03de282c504825d1c4901860028a1f005e27f409b800b140a191c2e686430c9a00b40308a1b00c603144fc82471406385c510406189aa134c056402f805a18fc0028a1f0c8617843268001140200e402584d709aa134c06885b100de1a9422480a9009e028c03089fb141a01c44fc80c5005e28440d182a7143a0e6c50d80ad87b20dba017c001140200bc50b40a98016281405780b713f2045c50e40a38002280435284490072012c0278061141a285c05f800114023b64068883505aa2844505825d1456389451281ef141101860f881e503e607ac5088a0b144a282478481a109b23c1427782ab00aa1592002c00b140a18fc2ef80011402012c00289fd01a203d420a859101e5001626980011402190c32680ad143600b431f800b140a028c50185e10ba2192431d86010072012c0548061026a28440928a25008e013c0f681e703e228245058a0d03421224125825d142e27ec41a8005013902b62268a4a808f135c02380b5015e28344fc8f150e2a08ac0d88a08815300b4321863f0016281405186030cde17d40548411017227e451083c9015a02dc50e40ad940a012c1e48a1d099602b205cc02d0c8618fc0058a05014602a45018cdd053215d45108a23001600045008039009618fc0168a05015e013c20886430146280c301866f0bea174426b84d502fa27ec05380710b6202b40058a0504960004500802d0c8618fc0518a03084e1044301866f0bc21934324862d0096134c05c8a4b091e042c50d81c905c2282c508865919b2334205cc0011402041423e82e90b56284466c8564815b12340c98449028102a67108a02814717840008a010072012c26b84d5151e035c224844d0b62286c037807500e627ec4fc80bb0146285c0838a0b04ba0dec5068a25016a07cc02740638c7e19240008a010072012c269839b0c8a078402780ad017227ec5068aa315b60a9c0ff8a25141628440ce8a088077000450084d3071a0e2c1c78383143e28745128a1b027603242bd813913ce282c50881e31411002e016864314460004500803909ae13540b88177140627ec06b83928003288c0ba8001143200b426b84d5140a002c4fe8a2302fe05ec4fd8a03006e02a403a80d302aa16c42f9400b940a000450c84d509a603647588449144611740bf817b055e118c2328a1f13f6285c5018a1b071a02a403a83110c9e190430185d306ae28e43628eed0822092c5068a0b197203f423340018076018c50f800b141a000450e80b90096280c511817502fe28144fd8a170996065436240018002287c031c131155e288201dc17b144500061cf803b000200a401389fd13f204ac0638052800300045128395001628340f98389140a0a7c0c84001871228140058a0d0366000450580631436069c14f81eb02290a7e01e80b5009613542698d230b6a17e4326837108923ac44fe816982d22e020d3c02b0229018e1a38e4500c500060f2800080c73c1c27881a71e7a148201dc00b141a0e24502806300ce078401d8a250af6282c00081b3870e064650d83471c36288a01dc1e1016a012c26b83950002282c0fd81f714222824092869b0ca217fc2fb81b30b220642000c0b50096000414f89fa800300ec26b84d304a2074c2e486070b6a174c000809c872701d42d84389873e2cbc064816d14060784096800b141a135c2698173142e27ec05582531472174c303865103a6282c0fd83a314220494512400b8016065e1e38a2082d305844fc811787922882005ca1d0a7e281405b800b143e0e442658117089205a40cb89fd02c2081e4fc81f5879628820cbc04b1dae10446a34169940a287450f84cb072202dc50f8a050096065c24841178a7e281450e800b143e132c185411589b62822089cd8b1435002e29f8a05067a284450e804b09ae135409883a1022a28941038aa302d227ec062803713f2009c0388117183a044c75880cf13fa023c00584110935045e22e8a22822b04c405b804b09ae13540fa8393071228240ff80530bd603144fd89f9006e009c7238071022a045c2d8438983ea00ac08a8c1d1d62280c4fe81f90bba1bea14fc17f144507e626b829f03650496269858d03ea0e54283411588be286c01e804b022a0e242eb411f816e02d450e8a0d03f20eaa08ac4d509a6112422f8a1b07120dc2025c547140a0464500811f13fa03640928a11024e287c025811509aa134c758857f1c461124208843314363b8c50c4547867e284408d8a010a7f05d45114529867e33aa227c3fd08da11cc249837883a31624224832309923eb400c8e4112e613ac2d78529089e1c0c38288d1119a22a444d831f03a1113e72080190b1213242758973089e248c3718982889f153400c84c9089e255412c89f2889f084c2c48de90506148c2b385a9063e113c1988b950aea003465f813f15390c8e18584c90a7e08ec19187e91c8213ac40e82590fb114fe7d6830a86470c8c3d18da106461e8c41084eb0ace1f643e382df0a7e) (q (ReplayFast.packedGroup 6 0x3abc02540f990da32bc07c824314d608ba082c17302ea0d0413280a7047503f61b9805281eb0bc4177805281e72c5c56b824f15bd03b60fd81f70581037600c80ac81b3207c5d240d7980a30041518c508187086c18680d9048a030c10d8ef901ba06f40998f991b4a15742b180d701bf3a1c26040dd848a01ec7558da50aba158c14a806d19c600941af862109ba13b464b40d9848a030c10d80d91df20c3206cc21b061a091406c813b1b4a15742de80d681b3080c13e40d7851a0a4c14a80c3043605bc77c83cf00b214e402d859681a70dd414b404380862fb2068c79b0646031403a857306ce34b427d87a915a624943ae86a908ea19e46c2875f0f3d033e69683671a322b041e940c5818a01d41ff845501b903263f6831d104d02a675780a880eb12fc03a80c58f42206c19188190ace372c36a86750a4e21c43fa407581660bd403a8223018a0c8c25f803f1b7e152411d82ff10da15e409f80c90cfa1a5c2ea88110fba208c3ad87fa819317542e34075818a02b42b783230192328c36a86cd0dae196c68a85b900ea1fec06687f307fa15cc1b38ca502463f3203ac3ad07ce14d420b852d094e0f742688075024e06ba066c6d30cc21b5c2be847d0c6e143a064c7a70f360f9c0df40c5904e0c8c3d480c710263eb472082690fbd02ce19180b3018a073441380c783821ff2062c0b3104e02cc3f787df1f5a1324720823b0173096441240b381660c8c05c8527063a03140e683f9018e159c6f6857d08fa1b5c393828b0a1d031e0e6872b0ff50316108831d0a4e3eb411d80c50a6a1fea062cfad0476159c6f685ef0daa14cc3e840b981660c8c3d3879b0ace031405c879e818b398404d40b9898a3eb411d40b38f321f843f683230ace372c36a8675096502b619180ad0f8a170423e857d0f9a148c05987c31cc2114a059c0ad0f8a1f3419187290f8102be6a28416815b1f342e083230f82067c72087c8815313e47a184f6814f30ac621825115d501be205835080c3018403740a58b3a152a039cecd00e5011e2ad804681470ecc72e409183a20c2a046c13d155d01ce76a82a080e3015c1dd406f8f9e1f7c18e879680c71f3c3de83190fbd0186030831f19f9018641d8327124d00be23d802e809f3c5c535404b82d6300a01dc52f0a562352002c0051dd212ac002804b18fa0014025803b17890136742802d1daa332428a404b82ee012a01dc0050032013414c804b02ee2e1c1a0833f0075012e00c804b1dd1013677481730097138c76a804984f602cc28a403984c63b52016cd371da900a608c8028800b00140168519083d00b60bb8bc5000b001419d802d02fe29f2016c005066e001419d8049076e0ce42c18f670b2228ea002c41f02e6006414c8039000a00b412e846680730cfc20f4005800a0cfc00c800502e6012c14c8341005b116c01c802d02be172c632402f805e30a2025c33b000900be23d8b7d05a63152002c019005e107c02682b51ece001416783b6800b01340178019083e0af402582b51ece07b41588299009e012476b8061000a0ec409482e70c4a189c2e485ff0dd637f419c8583045a170a030ceb1005d013e0818009030501362798bce80972f1c0ab8a828093295c0ab8b64808f157c1fe8ef0807300e452b403b989228ec62f403982be2dea017c05f005e0cec0ad815d02be2932017cb0914d203b4046816702b60cec02f402d94ae2a445348a9f14762a52014c0d7007202dc69f4027877e1ed2005c2910581001e09e849c800b11846f44001800200140cb8a188003001450c84d3000e287c1d08001005210744fe813708661e142c5849a8003288c0058007143e001450c8a210856385c4fe8497000e287c50e80011402112422c80271435002e501800b00e627e400281f51431002e0058a050002280406b8005143200e402584d709aa16cc2fa820702ae037a005c007143e001450c800b08562882013c4d509a60752005c0051432001c50f813b1f7d001e0038a05000a28640008a010072012c26b84d5001627f45108e6508720f2c6ec8a0313f2033c01380730b66178c01681088017001450c80011402002c5118001140203440148005143200e426b84d50d4a178c2d98a21079627e4038807313f605f45014007943a0e4405b84cb000e27f40028a19040e058401d802d005d00ee02585fb032500be0258653092100b60028a1900022804005c449089a044a003ca1d0996001c005843a800f001450c84391441001626a8005000e287c1c68354801735142754007800a13541aa800b143a0e940168a050276032402981e1000e27f41c783830076289450d86050272279c2ff8a1103f22822016ca2109aa001401689f906aa0e0c50d800b143a001c4fe8a0f0bea02440e289fa805b002c1e48a1c80171354002838b06a9001e00284d5000e28941c78354800f13540028355009a0e2c1c18a1d1436001c4fd80c11b01001e09b826d141a0ea40008a01001608246708a11000e282a005c4d709a6031c4fc83331416094418a81d2800b192432186030c1617442fa800b140a00141c0804d00920e341c5838f0706287c50e8a25143600b4506816913fa00bc06080c713f627e4053824b04a20334505402f8002280426b84d3026e08246708a1112d6282a016c005071e28941c58eb7143900160058a050c86) (ReplayFast.packedGroup 6 0x23044f180350216185c431899d0a6a275201ac01913c625d418f803b118200d43668cb31aa2251a01dc9e3061625d418f80190eda1da4125899d128e04ac4ea8b53098e157c2c389df0a6200ec01a86a90d9a32cc00a852307ce249427f8385031e063430c81f31d7e19cc10884110d1e04fc25b412b93c625d400c83030c36218a00ac52300290496003897280cb001c6e6403b8b6e19e44f18de30bda26ec69389d4806b278c3388dfb1376329c431402f887e0bf2003c589061604ac0038587005e1f7c3ed89f10fb900be30b812b000e00ec092802f006a0ca400c4035806a161c032832712ae253c58789348257001c01d8125006a11f43ee8959064e04ac3668d15027a185c4a6413d88fa1d7c49940658b5631ba01dc5611bc900be2c48002800f15846f2803b006a161c2c485790c2e16ac09e80190652366475582790292089c00384c105660d741be8065073236740ec40078ac215e42c380350076379430b85ab027a00646cc851f065209e46df8a4910da16242af802f067e001c1788a8d072e2c6a017c58905863ac4017413d81da31f409e8d6d061208ec2868c330b8a0b3c579414d892e0dfc62d413d86260ca419b80ad18be0a142b782cf0b461b5435a8697102e13a440c4007998e001a01dc5ab006a161c01d8827104a11f430b881b1aee1ff2085cda1003100ee01a85870b12157c2b08de50c2e00646df83291b3221b452482790a3a147c00b803b07ce00ac19f8b1905ee2da201dc13f0006005c01d83e7027a11f44fb810b13dd04f663d8bf918de30c45e88c8904aa05941cb8af5146d00d601a8589061500d609e85870b1215846f280350266218c43085670a4613f4355882b1ada36fc18988330f02168201ac13d0b0e16242ac814d1bf60c9c36a860d0cea00d40a782fb117d053e207814c806b00d409e814d1bf61b5433a8589029e13f40cf89f51149053e01a813d0ac214ec1108d6d0672099c0e3873e806b04f40a68dfb0daa1a5c30683270b0e16242ac894713be00d420788c0806b00d464d414d8b1220442c38589101e16243ea813d029a0fec11d414d8ace16242b08d6d1b7e0c4c6b287d5015a1b4c16f8fc4827b16242b089e31bca219409e890b0ad6145c2c3858913c225244f1857909fa14ac2928f6f1e9639c42a088c2827b16242b08de510ca161c4f0894913c636fc1fd88c281d70a44075413b87f2298433d86690136383c3568512827311dc284413794be390c1a141358822153c2c2847707e225fc3698669039615b4325841b0dae16e43668d150cc21ca430b88a7115a026c2238ec31a6a14142818f950e2236da06bc0d714f104ce0928844825737e46f68846824b20f409288430256049442183e7105219dc4234125824a1cb441f4125824a15d442485230ada188c39486cd1052210465981290992210c2e78617197e04fc41d806105063f4a095c849108a211c2b3883d025333dc36a86750cb6148c1f38e93049a154438f412580321e5a091c9f715620d4a054c573015102f61f383dd07b602f471441218a6e364a06cc067163502ce05980d8815332947c280a8823f06e40d5855d09bd04662918cf50dae16e436a867507ce18547bc841709a207cc1ca847f1bcd045e11e877e822b2bb42658aee8227053c206410d82a210d2085c3ad06da112c74d41098a46097a079c0db0589029e07980a6820f005c3fd41058a76184207cc23d03fe1dfa077cbf3155629fc0b28eef18d503b603a84c080a301445ea40bd8c2a345c7bc404f81a21e72009c0131cad006e07680191f5a08ec01581990336013c00d80bc809f3e9c28e84c9067600ac1a0819b0c2e030c027814d14ca0ef200dc5891f4e13247428fad00560d040cd801d0036113c1ac84c10e5e01e447240bd8b1213247428fad017a0434077802102a6113c13080e881df1624264872d080a0f5a076c33f067600ac0cc819b0aea13242c480ed07fa11ac5658ea681db15d47788ceb0ac611cc1e1846c80d70a3c0da405985a2046c1184037833e2232015c05902e60d0401b802b02da05d419d833f01e6099411d801910da12140488e851cee03e40358ba3059e2eb2035c889028e01ac56140b3903e2e7c12a8abe80d72e8c5d48bb703ca02ca02cc173068200dc132802b02ea0664079823b00320cec19f804a806f0cec0b681750682066c01b8e251d0a36cc0ef8a4901de089406e8eb3049201aa01bc02b02e605b40ba8199033600dc0298a2d00b200642ba86a080b307dc02c8105046e03b2082c0dd1d663474035c28914c500de0b9834102ea01ac59d402b867e00ac00c833b033200dc02540b381560a9418d8613045100de0b98341006e099419d816d005600644368175031616241fb80911d0a02cc05380f9890a051c46488a7118e067c46540b384ca2e9440f8baf090a0c7c4658425115d00de0158019067600dc0598b831cb502ce19d802b02ea00646e68e85149100ae015833f006f0cec0ba819918ae319c01b80dd009710a4211403785320a747598b488057041419f833b02e605d41a0819b15d6310c62b8c67006e02ac02580591c4a30241248f2900560a6c077843101ba077c63f8e5b02423aa422f8c7a8097066c0cc834102ea05b40b9833b020a03e419f804b020e3b5c05980c4820f33ac15f85611b9a3892025c0dd1d66)))) (q (q (ReplayFast.packedGroup 6 0x3b5403c85610176060c742813b19d60b1c097833d160e11040168d9c8147001c6ba4075998e0dcc17640638682018c30b8eab04f2052400e8075014613040768057056610041ae827f1bca0f3c0ac855d0a6e392c6e981a91d62037a051c063029209e475580570146032c71881590ac60daa051c0631d56052413c801d05c901d6031814904f2185c048834109923eb47d384070e36146c0ac8075151a331c04c80d7093d01d626080ed01460262031c00d09920cf47d6871b1f4e01d403180ad01f23d4c3974063868200342648fad09ea01d476b8e411f4e146c19e871b04761624048815d098212bc031849f1e5e36ac55789210e4a04aa031c0af001a0d0423482c91d463354021814306622bdc0314075801a0d042648fad09ea04447d3871b1c82162439683fd019e01d404c849306c6028c2348e1500e6392c7c18184819f146c06740d7803a3ab4755807500ae0d741e940a387fa0dcc05140d38292343c07d8d0d1b422c02056c00b015a040406b402782462732005c33d057e002c07d80690582396c3c28ed702be0d040698027083e08dc1918eb51551009e1a08181000a009c11b8aa90645034e1478ed70682054c53384c701a5054e07d8069051e3b5c1a080d3098e054c75a8a4682bf1c84436415d8982138418082770019056e1f3832105ba1ac20accab51d69055600d800c82a3023c00640c38682030a0a7c4bb027b05c46a6412d940e153a025c12d009504ee00c800c82570e845cd412187b60da41a241178cf216dc3c58a60801b00340e640c9840a045c15f40959b36025401240c7818e1082006c3230276032429187fb0ace15f423e800d0b421b4c330858f09f613f469687f902421fc2064c13b025604f4191872901923c443968806827b0c8c411800d0e5214b41f38543021104ae74284c701930c8c09d87290a5a0f9c064881905fa0034730810881930c8c1f3813b0e52148c39586770192108409587a682771ff4191882702760f9c4128e85098e19dc40d413b86da14c4191882708fa19aa095cca7100d02be19187ed0fc202bc3f387ef027607343f78e41018b067c1a940af8fde159c06283b50fde159c78c84bf015e1f8a006c3230ace031c056857502aa003411187e10fce32fc062c1cd000604f2006c31d029e0554062812b0ace031c056857519ae08ec0a88cbf001a0a0c11b813f19ee34c4364415182aa0564062812b19ae0ed42b380c7015a07341bf8d7d0a2236b429b85871b1637fc75440c582aa054406241598fea1cb41b241558646159c29180c7015a33dc3668d1502aa055c1b280c7015a0c8c2b38cf70d9a34540aa831d194e03420abcd15075a2984253855105f206220aac4a10aea088c3f0813b036e073404987e282a3031c65380ac829f04cc0a5804e8257227417e40c7818e0c6409583531c821f842b58003039a0c8c09ec5231cbe1ca43f38d630fc5031e09588251fb2206c1918e41018e204a095c29902560a64144856b1e96071c69b823b039e018a095c2df00c5042e08380b3021632ec40c410b8216170405988270ade08ec27581290ff5042e6d081068167041c00c80b311ae148c6d08485115a13ac729813d0da902ce083810b016626244d9895909d60cc41f3812b0316006c212800313de131c63d872d140d04ae1378019065a042c1a1815105e20554095802d04920adc2d3412b821600642ba826f02560adc24086db0b4e0f240b18bcc82573ca41248fa71636131c2d5821504160602059c107021600642ba826f065a13ac095834305e205440aa831f12c60f9c0ab805b029e3ca41248fa707922c6c5e684c70b56056410580b2829f13ac18f82b70db6058c0a7415789d6041c085831f12c60f9c137801902a20cb41a1802d04920adc047814f072e32320aac019065a09bc1a1810d005a092415b85a7049e10620a8c32d068615d46d98e250b0e390474282490e2e08542638ed51f060602095c107021613ac00c818b029e0c7c19f812a829f148c4b183e709a21a2c09ec6751efe3de2095c18b09d604ac00a80168257062c1378019020e042c19684eb0a46131c0b881770d9e0054086853d134a258c0fe83e8820f00ec083885d0f4e04ac003813c825700ec3d388730a4604ac4164107807621cc29187a7105a0064083846f138e04ae42985bb0265041e43985230c461b3468a87ac8077041c17a803b04e213ac292822b0256161c0a8831b029e1bb20a8c2f50fba032412b412b820e0bd401d820f04e213ac292812b0fba03243fd833108f20862095c107007613ac292831b0256053e2dd8d71078104ae08382f50076083c13885250456256437683310c1e0862083c03b09d6041c01a812b041e09c429287fb1366258c3a780070daa18346e481ad003204d6194886d05fe1c82095c2710a4a185435485b70256209c3f687291946001c40382ff0b8104ae13885250c2a1aa42db867904561d7c095874f0c2e27ba095c98904d61692083c4eb020e26244b187ed07ce0f02083c589041e09c427585251c720b6400c8e410992041c40c8471104500ee447803b090a08ec00388d7025600d409a88b9027b0bfc00c412b800e38e400c403b911e235c275852504220c74456823b1ca61b3468a8cb31b521a3c464813f0e5a39dc45c8729006b204400c80350076343400480648077) (q (ReplayFast.packedGroup 6 0x13ac018c523022e0f9c1ad4015875a3eb458f84c90a4613ac08b83e7002a195c09089ca802b0eb42248523022e0f9c32b86870d52028c1ed8545099a3de401e8369070e049c28083450eb219ca005c00100d6148c0038035061600dc1d6852d0e8a002c72f811707ce00c432b83db06da0d4c4e58ca7002900de01a83f90a4626bc4b184d30b022c742e08037132600341818ca710b100de291856d0c4634cc01b81450d6a0a2c03a4015863e0c743d3400b8e5600d2000ce41006a01ac29180070016003413585a50d9a3454000872b1d8a258a000c0071c820034035830b0a46002c13585a50dae16e436a86750cb618347428009000225ec434877b0efa269401d82110a5a0f9c00a86151ef2092c11987630c3209d427d8593075e0fd42e98369013a0f7a005c587000e017401085750386329c171871700163a9404a406b93de01ac0428e41061626cc7208035000e04e40504085800e2624439806b13de26cc1d6852d1c8200d441381470bca3b12035c4eb13ee14ac4f78007136601ac2928873010a3eb404580970143273c653805c812f235c1f383ad0f261e3c5c78cb10906121c33e8d150cb619d434283dd0a16134405580b304e5022e00384fb1b8e0172042c3e7075a27dc01a832109723984503406b89d627bc4d989f7000e262403588d70a763eb4106803480d70eb44fb852b09a6084c052821d0d4e21c44e74063804201e2027c4c91daa0212012c00700b90086196806a803f001c001808b1f5a13242c484ad00ba15d404b80a1003e082c01080e9004a02047428011052e115c2b280ad0822013c11f843307a5013e02e8a49015e08ec0278063021a0c7403840ad800e01740018589095a1e1411f823718f9028600184c9095a010204bc0030992162428d85ae8117162478c840506ee0172035c32b00b901a629584fd0211017600c80dd001a02bc034832f06260a1c26480971c82084c03580710a4636ec02e86d50fa214cc3eb4071904e02e43ef406b9cee04fc7e98d390db2396441387df1fee2092034c06b0032018c034406b80320a2403c800c80d300640068069003205541a181a500d501a600c84c900190196138831b0909016e29186150d5216dc08b897f05f900de2b6897f1b1a32aa018c5670ade170200ec88b1122220c01b888e800f001c30b801d0a7601946df8fad003203740018069020a00c4050817d1a3a32bc6f5833701da3abc2ae83eb16e2354c1bf84b10299007602d83290039016e02d8596803b09e400e8eab00b6001c2cb81350aea3e441468da101160aec1a783491e8a01c476d40a98a3633941648e0b1c763d9202dc05b00d30ce419e80630032022c06982c280b7016c74280688147045c346406d8086094c08a8ace80d3092c034810b024a09c400c806d01221ea43cd819f0f49016e034805b0992024400c80dd00da02a2034c06900b6024430b85230a5e006406e856f1c9e341436a86750c2a1fec3fa80cd09fa1fcc72087f880db001c6f2832b01461574149829500f20d0c254821503520f3a034c06900b70a3430b824b06520494045886d1d5635cc260817d00b501a604886170496001c00c80dd0ffa1f7c40d8827193a15ac16f88091ede01a465288251c4a14dc1a58ce300d902a61258271020e1b7c3cf87a90dba1e6c2b5811881470cac0614099880603aa037c3b900dd01261968048812f3eb403c832d0b2d022e00382fe80f3006c039407588ee03c406a8d13130a19a405b8e6280e33d3c34a83a71bdd01b62c38537015101a61b383fd0ae601b42218eb31a5a35ac25a8565086e01a41498f4f09da01c2036c72d07fa3294696820306ce15cc249849515e2014c2c584b50aca0a4c0368d8f069a01c47518097077a09140738307011501ce264801080d731ac0e883e703a2050c74285890b5e14ec008813700821c6c035833d09ea314c0bc89db198a0804187807300ea31845718c0b01c6308a03ac14318e202dc70b8f2b155e2d0c6398a4f12c2340a039cbe917c22f241ea84e480d7050c74281370b2900462c485af0a3a3a14008807300d60d141b082c900ea0744678830901fe2a3203ac0410b1216bc28e806b07fa11b4070872d1f0501ae1fe806b092a0d0c12082b916dd01ce03a801100823a1409b858900f201cc03d85af0a76146c28e871b030e127c0708ce9198e047c0124075808200442c4854f00e611b47d1836102862a3476b84c1012e32ec03d85890b5e14ec38d8075081a1fac07e40758032031c06e40738ac610242028da51f0500462c485af1d0a3f7c13f8011003a01cc03a840509821cba03ace850b1216bc7ef8011003a09fc28d807503d211cc098812b013101d62c485af1d0a3e8c66a82c91c9501ce1fe806b1f460b241bc839d1abd01ae24a84930131004602085890b5e14ec7ef827f1f82004428d871b013206e40eb80f700e901067428183030a028c7d68fa70b12043c76a80ad07fa01047ef8099092601cc1f04041815a028c0c28fad1daa032c1a180bf00c60a0449083ed011e006420f806b0081032e0c280a31f5a02b47428e771f4e146c76a8589019615d46f482ad011e10b407680e707a1032e00c895305e603b41f683d0815b060c76b80ac8177009c175893f04b225ba056c0a31f4e146c0c28fad1daa023c0ae86f281470614051842f02a2) (ReplayFast.packedGroup 6 0xcfc003805d00960d0414c816f02e23a1400e800b1c622cec2f881dd021a221a005cc5318c230e402c8b768013003c00a800900160014003809100ba3dfc1f3807900060044096847d12ee01e40028091031610946a689d68023322464983a71cd1002e0038091001e005400483e700ba00140c58341098e01e4015817100221094005809900250026003802900110056007831f002a001c04883e50dae16e402e800503163644653895a802b02441f286d70b7200140c58f38801f001c0488005031601ac1f3800f0ec20f92007c00701220014007806b07ce005400b801b0021005e00384c700363a144bb835309fa056a00ac00700c2052c42f831b012200140c5806b084a04f4435400f800e018404880050316003c742801b00d6000c1f38015002e052c18d842510be053c435401786a625dc008836d08fa008c6434015800e024418f80c4801f001c048800503161324263806b07ce003c008831b084a21aa008c9770cee25f2007c00701220f9c002818b0a460c7c19380a3109900264b28027134d00160088019000e002400284c9098e000c26085ad0b5600542ba8ca506ce06ec15c82b70472003c02b8055011e01f429040158022006400484c70b5616b400284c10aea0b2c1a18565064a0a4414780570f0e2942008c007000a017404885750022060c00b83e70082061400a801f0df22b1c71880c1059a014a00fceb1056200fa008c05d0aea001400f801d004200441e48e85158e0f1c58d803f0b12158c012807705da0e947a7402596360f1c742818700ba15d402d8a2707323d3a010c05d1b9a161c2c48561030e2c6c758806705e233ac19c8b2c803b00c40484011803e024402e800500220084022802506723a14021805100da00741678c2d1a02077401f80d8804b050c022805d030e3a141a180431492009475880c90059009674280631e56018413589210d820b3c16b816515110086008805d000a385c256802d01920d0a008c01f0122017400282ef066e0bc419e80111c2e000c046802d007e01ec2b182911c5600f2008c051028601b40328485063e20bc0088b1a803f02440028179002a007c0108397002e3a1427a8fc307ce0aa40778024805b02c41f740258686021c021805116d204cc138801c8043001402e8dcd0ac200840128ceb0686036c044825a804b001400a8dcd0b12161c0018017004202441f3809f00ba15d417780f5004a1a4416680b10285009602e8575193d0086048801707ce027c6e685890006161c2af85610a76007c002805d066e0ce4010808319920b1406d80890a4100860bc811d0496017414c8267043e00840288043008a2da419a862919b50086040805d038a360471883c7079a3b6c079401f800a00540bc80910042005c0318e8507ce000c00f8d3704f60b6a00fc021072e13d40a1824906861a4405840159dd200b41e28038800b005402480051dd200840264005803e00540028091151a3d6c01b8187158e3bea00ac09100be013c0198009000a2a3419c80251d0a061c63e8c49158e38c477d8b2d0b123e9c7e781dd01520bb41a28047002a0fcc242405f895a00ca027c00502f200cc004804f0a9e10f40a0404f800a00cc004800700e212f2019c005047e036c003801f0122013c0be803300dd013e048801f047e00642ba80050092061c7428a8d00de3ac45b88e150689012600c8575000e16ac00285ad04710016024841f001200140c2404980be00640398041009e1324758818100923ba202fc4e300be01ce004818500423ba2037cf3f00dd01c606d817d006601be7108ac71519016e230845f00de016a035c00d10960c9c18d896480b712bc089403d8d660f3201dcc4718f62e1462e85e916a100c61f38016805f02441f3800d0053131c00b402586520092006c007001a1324003800d0b1202bc0148523004a15d46e6823b005e000400a856701260a0c11b862f06260c7403c80d0805f001c057800d0b12373411d8213005200942ba8e771f12384c09f8283046e0c146988234805300a411d8007001a02bc72084c900e100a60038fad0019009e00a8001004e0ff42c484c91c823eb44d888af09fa00a4773846d05920e6c2b98f4e8053040c49a828b1a41009e00a8935133e0094653885b0ffa0c6c10881471d8a18e43474015804e00542a7800b0002001c20981c1132a052c49a4027802a009c01482fd094a1ca42a740298002009c25182fc804f000400a80270a9e01fc017814b125618ac1f286d70b721b3468a86d30cd2026c2be8ec31a2634cc282850300521332017c3e50dae16e43668d150da6198433489f10ace1cd44c58991013615f41fc8ec30d6a11442828503099a133c10b8028804f00042b38523002a0eb429680270496153c273803107ce016c64e81170e960f940518e930916195c35486cd016a155468a8cb302ae02f46e140278a9e159c2738129193a22c200ac00b000239047d6854f002a009c2b38c9d033e04a445b402787ca1b5434b87310296111449840158a9e3eb472084c9000e009c17580bb04b2327449a400b800e00bc00082fd029624b400082fd0ad2351420b854e800301ac000800b13d6269400a80350616056c39484fb1a5a0bf200ac00b1f5a00ec031886880170004035800b1f5a00ec00a806310b100de0108072802b148c3a2801508ea))) (q (ReplayFast.packedGroup 2 0xcfc003805d05320244001804b001611f46278b7918c630ec1688a3b0236336c5d9862502de17f457282530669002e0028009067e001c02e804b06820a64048800b001e00441f3802f133e257418b89968023130c630400f80960f8c7348399074e38c41fa800f03b61262007c94900d22512005c0050012) (q (ReplayFast.packedGroup 1 0xcfc39684c700160d047428299096e05bc79f8ceb057e00ec2b08cc908ee2d4c05388b8801715d42b1855f07fe03942944009800a006c00280090682) (ReplayFast.packedGroup 0 0xd000a0cec002802b00120004002801b006a000c003809100ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21046 : (runProg 6 (evenMask 217) (s21046,get4 s21046 0) p21046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u102 Z2785 102) 114) 117)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s21046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4860 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z6193,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2117 121),(R Z7518 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3495⟩,⟨⟨(R u65 Z212 65),(R Z5206 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1231 u120 120),Z6791,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2252,Z7797,Z2252,Z2252⟩,Z3741⟩,⟨⟨(R Z492 u78 78),(R Z5380 u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1471,(R Z7059 u95 95),Z1471,Z1471⟩,(R u56 Z2673 56),(R Z4196 u91 91)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z5569 u112 112) u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1818,(R Z7275 u47 47),Z1818,Z1818⟩,(R u57 Z3013 57),(R (R Z4662 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z6553 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2164,(R Z7588 u95 95),Z2164,Z2164⟩,Z3575⟩,⟨⟨(R u79 Z321 79),(R Z5233 u126 126),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1304,(R (R Z6853 u47 47) u95 95),Z1304,Z1304⟩,Z2295,Z3801⟩,⟨⟨(R u4 Z560 4),(R Z5423 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1517,Z7080,Z1517,Z1517⟩,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R Z4306 u126 126)⟩,⟨⟨(R u65 Z840 65),(R (R Z5725 u103 103) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R Z7323 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z3180 u64 64),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5093 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u118 118),Z6737,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2185,(R (R Z7656 u46 46) u95 95),Z2185,Z2185⟩,Z3620⟩,⟨⟨(R u68 Z367 68),(R Z5282 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z6923 u95 95),Z1336,Z1336⟩,(R (R (R Z2397 u78 78) u112 112) u126 126),Z3861⟩,⟨⟨Z605,(R Z5473 u91 91),Z605,Z605⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7133 u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R u56 Z2881 56) u64 64),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u114 Z905 114),(R Z5765 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u102 Z1955 102),(R Z7384 u46 46),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3352,(R (R Z4788 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5160,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,Z6769,Z1167,Z1167⟩,⟨Z2225,(R Z7735 u95 95),Z2225,Z2225⟩,Z3710⟩,⟨⟨(R u65 Z424 65),(R (R Z5325 u91 91) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R Z6992 u95 95),Z1403,Z1403⟩,(R (R u114 (R Z2609 u113 113) 114) u118 118),(R Z3980 u78 78)⟩,⟨⟨Z663,(R Z5537 u103 103),Z663,Z663⟩,⟨(R u114 Z1746 114),(R Z7193 u95 95),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u121 Z2938 121),Z4591⟩,⟨⟨Z970,(R Z5809 u126 126),Z970,Z970⟩,⟨(R Z2003 u47 47),Z7446,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3422,(R (R Z4815 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4866 u78 78) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z6361,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),(R (R Z7536 u47 47) u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3503⟩,⟨⟨(R u65 Z219 65),(R Z5214 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),Z6812,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,(R Z7834 u47 47),Z2258,Z2258⟩,Z3760⟩,⟨⟨(R Z515 u15 15),(R Z5387 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z7064 u46 46),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2717 u120 120) u124 124),Z4236⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5584 u124 124) u126 126),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1828 4),Z7294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u127 (R u121 Z3037 121) 127),(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5058 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R (R Z6585 u46 46) u95 95),Z1070,Z1070⟩,⟨Z2171,(R (R Z7601 u46 46) u95 95),Z2171,Z2171⟩,Z3583⟩,⟨⟨(R u4 Z339 4),(R (R Z5261 u103 103) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z6870 u46 46),Z1313,Z1313⟩,(R Z2320 u46 46),Z3827⟩,⟨⟨(R u4 Z566 4),(R (R Z5454 u91 91) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z7098 u95 95),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2806,(R Z4378 u103 103)⟩,⟨⟨(R u65 Z851 65),(R (R Z5733 u103 103) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R Z7340 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u128 (R u127 Z3242 127) 128),(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5100 u91 91) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1128 u118 118),Z6741,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2189,(R (R Z7682 u46 46) u47 47),Z2189,Z2189⟩,Z3639⟩,⟨⟨(R u68 Z378 68),(R Z5289 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,Z6936,Z1340,Z1340⟩,(R u127 (R u79 Z2446 79) 127),Z3866⟩,⟨⟨(R u79 Z637 79),(R (R Z5479 u91 91) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1694 65),(R (R Z7142 u47 47) u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2914 57),(R (R Z4548 u103 103) u126 126)⟩,⟨⟨Z922,(R (R Z5772 u112 112) u126 126),Z922,Z922⟩,⟨(R u102 Z1965 102),Z7413,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3359,(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5169 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R Z6775 u46 46),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2236,(R Z7755 u46 46),Z2236,Z2236⟩,Z3719⟩,⟨⟨(R u65 Z431 65),(R Z5337 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1417 u32 32),(R (R Z7005 u46 46) u95 95),(R Z1417 u32 32),(R Z1417 u32 32)⟩,Z2635,(R Z3996 u78 78)⟩,⟨⟨(R Z675 u46 46),(R Z5544 u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,Z7221,Z1765,Z1765⟩,(R u57 Z2949 57),(R Z4609 u124 124)⟩,⟨⟨(R u4 Z980 4),(R (R Z5821 u112 112) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u56 Z2040 56),Z7451,(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3428,(R (R Z4819 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4873 u78 78) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z6493,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2136,Z7568,Z2136,Z2136⟩,Z3543⟩,⟨⟨(R Z250 u38 38),(R (R Z5220 u91 91) u126 126),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u121 Z1271 121),(R Z6825 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,(R Z7844 u46 46),Z2267,Z2267⟩,Z3784⟩,⟨⟨(R u79 Z532 79),(R Z5394 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z7071,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u53 Z2725 53),(R Z4254 u91 91)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5712 u103 103),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),(R Z7298 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z3074 u64 64),(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5074,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z6718,Z1098,Z1098⟩,⟨Z2176,(R Z7624 u47 47),Z2176,Z2176⟩,Z3591⟩,⟨⟨(R u4 Z346 4),Z5268,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R Z6879 u46 46),Z1320,Z1320⟩,Z2330,Z3833⟩,⟨⟨(R u68 Z581 68),(R (R Z5459 u91 91) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1564,Z7113,Z1564,Z1564⟩,(R u53 Z2818 53),(R Z4414 u126 126)⟩,⟨⟨(R Z887 u50 50),(R (R Z5745 u103 103) u126 126),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u53 Z1888 53),Z7356,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3317,(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5110,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z6746,Z1135,Z1135⟩,⟨(R Z2212 u47 47),(R Z7693 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z5296 u112 112) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,Z6961,Z1347,Z1347⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3875⟩,⟨⟨(R u79 Z641 79),(R (R Z5489 u91 91) u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1706 u113 113),(R Z7164 u47 47),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u57 Z2926 57),(R Z4562 u112 112)⟩,⟨⟨Z938,(R Z5789 u112 112),Z938,Z938⟩,⟨(R (R u102 Z1974 102) u118 118),Z7428,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3382,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5185 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u56 Z1186 56),Z6782,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2240,(R (R Z7763 u46 46) u47 47),Z2240,Z2240⟩,Z3727⟩,⟨⟨Z461,(R Z5365 u103 103),Z461,Z461⟩,⟨(R u96 Z1432 96),Z7038,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2649,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u79 Z735 79),(R Z5552 u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1789,Z7243,Z1789,Z1789⟩,(R u57 Z2956 57),(R Z4613 u126 126)⟩,⟨⟨(R u4 Z987 4),(R (R Z5844 u112 112) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),(R Z7475 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3458,(R (R Z4849 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4880 u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z6537,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2159 u46 46),Z7578,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3563⟩,⟨⟨(R Z275 u78 78),Z5227,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,Z6842,Z1288,Z1288⟩,(R (R Z2291 u112 112) u124 124),Z3792⟩,⟨⟨(R u4 Z551 4),(R (R Z5401 u112 112) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z7075,Z1507,Z1507⟩,(R u53 Z2736 53),(R Z4286 u112 112)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5718 u103 103) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1851 68),(R Z7303 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5086 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z6732,Z1107,Z1107⟩,⟨Z2180,Z7646,Z2180,Z2180⟩,Z3596⟩,⟨⟨(R u4 Z353 4),(R Z5274 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,(R Z6897 u46 46),Z1329,Z1329⟩,(R Z2345 u125 125),Z3854⟩,⟨⟨(R u68 Z589 68),(R (R Z5466 u91 91) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u117 Z2845 117),(R Z4520 u103 103)⟩,⟨⟨(R u114 Z897 114),Z5756,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u117 Z1914 117),Z7360,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3337,(R (R Z4781 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5145 u103 103) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z6764,Z1155,Z1155⟩,⟨Z2220,(R Z7720 u47 47),Z2220,Z2220⟩,Z3683⟩,⟨⟨(R u65 Z415 65),(R Z5317 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,Z6972,Z1367,Z1367⟩,(R u114 Z2601 114),Z3879⟩,⟨⟨Z655,(R (R (R Z5506 u91 91) u124 124) u126 126),Z655,Z655⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z7179 u95 95),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u121 Z2930 121),(R Z4577 u124 124)⟩,⟨⟨Z966,(R Z5797 u112 112),Z966,Z966⟩,⟨Z1984,Z7439,Z1984,Z1984⟩,Z3413,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5200,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),Z6786,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,(R (R Z7787 u46 46) u95 95),Z2245,Z2245⟩,Z3735⟩,⟨⟨(R Z487 u78 78),(R (R Z5371 u103 103) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1455,Z7055,Z1455,Z1455⟩,(R Z2665 u113 113),Z4150⟩,⟨⟨(R u79 Z742 79),(R Z5559 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u103 103),Z7252,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2999,(R Z4624 u112 112)⟩,⟨⟨(R u68 Z1002 68),Z5989,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),(R Z7480 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472,(R (R Z4854 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4861 u78 78) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z6253,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2119 121),(R Z7522 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R u65 Z213 65),(R (R Z5211 u91 91) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R Z6802 u46 46),Z1235,Z1235⟩,⟨Z2253,(R Z7809 u47 47),Z2253,Z2253⟩,Z3756⟩,⟨⟨Z493,Z5382,Z493,Z493⟩,⟨Z1472,Z7060,Z1472,Z1472⟩,(R u56 Z2683 56),(R Z4225 u112 112)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z5570 u112 112) u126 126),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1822 4),(R Z7280 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z3014 57),(R (R Z4664 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4895 u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z6557 u47 47),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2166,Z7591,Z2166,Z2166⟩,Z3579⟩,⟨⟨(R Z330 u103 103),(R Z5258 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1305,Z6857,Z1305,Z1305⟩,(R (R Z2316 u46 46) u47 47),Z3806⟩,⟨⟨(R u4 Z561 4),(R (R Z5424 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,(R Z7086 u95 95),Z1518,Z1518⟩,(R u56 (R u53 Z2755 53) 56),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u65 Z843 65),(R Z5727 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R Z7329 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5094 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1125 u118 118),Z6738,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2186,(R (R Z7657 u47 47) u95 95),Z2186,Z2186⟩,Z3632⟩,⟨⟨(R u68 Z371 68),(R Z5283 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z6929 u47 47),Z1337,Z1337⟩,(R u127 Z2439 127),Z3862⟩,⟨⟨Z606,(R (R Z5474 u91 91) u112 112),Z606,Z606⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z7134 u47 47),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R (R u56 Z2883 56) u64 64),(R (R Z4545 u103 103) u126 126)⟩,⟨⟨(R u114 Z908 114),(R Z5766 u126 126),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u102 Z1957 102),(R Z7388 u46 46),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3353,(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5162 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,(R Z6770 u95 95),Z1174,Z1174⟩,⟨Z2228,(R Z7736 u95 95),Z2228,Z2228⟩,Z3713⟩,⟨⟨(R u65 Z427 65),Z5332,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,Z6995,Z1404,Z1404⟩,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R Z3982 u78 78)⟩,⟨⟨Z664,(R (R Z5539 u103 103) u124 124),Z664,Z664⟩,⟨(R u102 Z1749 102),Z7197,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u121 Z2944 121),(R Z4593 u112 112)⟩,⟨⟨(R u4 Z973 4),(R (R Z5814 u124 124) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,Z7447,Z2030,Z2030⟩,Z3424,(R Z4816 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4868 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z6409,Z1018,Z1018⟩,⟨(R u121 Z2126 121),Z7552,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨Z225,(R (R Z5215 u91 91) u112 112),Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z6814 u46 46),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R (R Z7837 u46 46) u47 47),Z2261,Z2261⟩,Z3761⟩,⟨⟨(R Z518 u15 15),(R Z5388 u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7066,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u53 Z2721 53),(R Z4241 u124 124)⟩,⟨⟨Z758,(R Z5708 u103 103),Z758,Z758⟩,⟨(R u4 Z1831 4),Z7295,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z3039 121),(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5064,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R Z6589 u47 47) u95 95),Z1076,Z1076⟩,⟨Z2173,(R (R Z7602 u47 47) u95 95),Z2173,Z2173⟩,Z3585⟩,⟨⟨(R u4 Z340 4),(R Z5263 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z6871 u47 47),Z1316,Z1316⟩,Z2322,Z3828⟩,⟨⟨(R u68 Z574 68),(R (R Z5455 u91 91) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1528 96),(R Z7103 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u56 (R u53 Z2807 53) 56),Z4382⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5735 u103 103) u112 112) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1871,(R Z7349 u46 46),Z1871,Z1871⟩,(R u128 (R u127 Z3243 127) 128),(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5104 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,Z6742,Z1129,Z1129⟩,⟨Z2191,(R Z7688 u95 95),Z2191,Z2191⟩,Z3641⟩,⟨⟨(R u68 Z379 68),(R Z5290 u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,Z6940,Z1343,Z1343⟩,Z2472,Z3868⟩,⟨⟨(R u79 Z638 79),(R (R Z5481 u91 91) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),(R Z7159 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2916 57),Z4553⟩,⟨⟨Z926,(R Z5780 u124 124),Z926,Z926⟩,⟨(R u102 Z1968 102),(R Z7414 u95 95),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3373,(R (R Z4796 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5170 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),Z6777,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2237,(R Z7756 u47 47),Z2237,Z2237⟩,Z3721⟩,⟨⟨Z436,(R Z5338 u126 126),Z436,Z436⟩,⟨(R Z1419 u32 32),(R (R Z7006 u47 47) u95 95),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2639,(R Z4010 u78 78)⟩,⟨⟨(R Z677 u46 46),Z5546,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1771,(R Z7223 u46 46),Z1771,Z1771⟩,(R u57 Z2950 57),(R Z4610 u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z5829 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u56 Z2047 56),(R (R Z7457 u46 46) u95 95),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3430,(R Z4821 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4874 u78 78) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z6517 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2140,(R Z7574 u46 46),Z2140,Z2140⟩,Z3545⟩,⟨⟨(R Z254 u38 38),(R Z5224 u103 103),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R u121 Z1279 121),Z6833,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,(R Z7846 u47 47),Z2270,Z2270⟩,Z3786⟩,⟨⟨(R Z543 u91 91),(R Z5395 u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z7072,Z1500,Z1500⟩,(R u53 Z2731 53),(R Z4270 u103 103)⟩,⟨⟨(R Z780 u15 15),(R (R Z5714 u103 103) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1837 4),Z7299,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3075 u64 64),(R (R Z4723 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5079,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R Z6722 u95 95),Z1100,Z1100⟩,⟨Z2177,(R (R Z7627 u46 46) u47 47),Z2177,Z2177⟩,Z3593⟩,⟨⟨(R u4 Z347 4),Z5269,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z6888,Z1322,Z1322⟩,Z2334,Z3835⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R Z7114 u46 46),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,(R u53 Z2819 53),(R Z4416 u126 126)⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5750 u103 103) u124 124) u126 126),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7357,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3319,(R Z4776 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5112 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z6751,Z1137,Z1137⟩,⟨Z2213,(R Z7694 u47 47),Z2213,Z2213⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R Z5304 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,Z6964,Z1349,Z1349⟩,(R u57 (R u53 Z2518 53) 57),Z3876⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R (R Z7167 u46 46) u47 47),Z1712,Z1712⟩,(R u57 Z2927 57),(R Z4564 u112 112)⟩,⟨⟨Z940,Z5791,Z940,Z940⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7430 u46 46),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3385,(R (R Z4803 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5190 u124 124) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u56 Z1189 56),Z6783,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2241,(R Z7766 u47 47),Z2241,Z2241⟩,Z3729⟩,⟨⟨Z462,(R (R Z5366 u103 103) u112 112),Z462,Z462⟩,⟨(R (R Z1444 u91 91) u124 124),Z7042,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2658,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R u79 Z736 79),Z5554,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1793,(R Z7244 u46 46),Z1793,Z1793⟩,(R u121 (R u114 Z2980 114) 121),(R Z4616 u126 126)⟩,⟨⟨(R u4 Z989 4),(R (R Z5845 u112 112) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R Z7476 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469,(R (R Z4850 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4881 u78 78) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z6541,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2161 u46 46),Z7582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3564⟩,⟨⟨Z281,(R Z5228 u112 112),Z281,Z281⟩,⟨Z1299,(R Z6844 u46 46),Z1299,Z1299⟩,(R Z2292 u124 124),Z3794⟩,⟨⟨(R u4 Z554 4),(R Z5409 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,Z7076,Z1508,Z1508⟩,(R u117 Z2744 117),(R Z4288 u112 112)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5720 u103 103),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1853 68),Z7305,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5088 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z6733,Z1108,Z1108⟩,⟨Z2182,Z7647,Z2182,Z2182⟩,Z3606⟩,⟨⟨(R u68 Z361 68),(R Z5275 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R Z6914 u47 47),Z1330,Z1330⟩,(R Z2346 u125 125),Z3858⟩,⟨⟨(R u68 Z590 68),(R Z5468 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7126,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u127 (R u117 Z2847 117) 127),(R Z4533 u103 103)⟩,⟨⟨(R u114 Z899 114),(R Z5758 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u117 Z1917 117),(R (R Z7366 u46 46) u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3339,(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5146 u103 103) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z6766,Z1158,Z1158⟩,⟨Z2221,(R Z7723 u46 46),Z2221,Z2221⟩,Z3684⟩,⟨⟨(R u65 Z418 65),(R (R Z5320 u91 91) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,Z6976,Z1394,Z1394⟩,(R u114 Z2602 114),Z3881⟩,⟨⟨Z657,(R Z5532 u103 103),Z657,Z657⟩,⟨(R u102 Z1739 102),(R Z7184 u46 46),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u121 Z2933 121),(R Z4578 u124 124)⟩,⟨⟨(R Z967 u91 91),(R (R Z5799 u112 112) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),(R Z7440 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3417,(R (R Z4808 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5201 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),Z6787,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2247,(R (R Z7788 u47 47) u95 95),Z2247,Z2247⟩,Z3737⟩,⟨⟨(R Z488 u78 78),(R Z5375 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1461,Z7056,Z1461,Z1461⟩,Z2666,(R Z4182 u126 126)⟩,⟨⟨(R u79 Z744 79),(R Z5563 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z7253 u46 46),Z1815,Z1815⟩,(R u57 Z3001 57),(R Z4637 u124 124)⟩,⟨⟨(R u68 Z1004 68),Z6061,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2097 57),(R (R Z7483 u46 46) u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3475,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4863 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z6309,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),(R Z7527 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3500⟩,⟨⟨(R u65 Z214 65),(R Z5212 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z6808,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z7820 u47 47),Z2254,Z2254⟩,Z3758⟩,⟨⟨Z509,(R Z5383 u112 112),Z509,Z509⟩,⟨Z1473,Z7061,Z1473,Z1473⟩,(R u56 Z2684 56),(R Z4227 u112 112)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5578 u124 124),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1825 4),(R Z7284 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z3015 57),(R (R Z4666 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4896 u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z6561,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2167,(R Z7594 u47 47),Z2167,Z2167⟩,Z3581⟩,⟨⟨Z334,(R Z5259 u103 103),Z334,Z334⟩,⟨Z1310,Z6861,Z1310,Z1310⟩,(R (R Z2318 u46 46) u47 47),Z3823⟩,⟨⟨(R u4 Z563 4),(R Z5426 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1519,(R Z7091 u46 46),Z1519,Z1519⟩,(R u56 (R u53 Z2757 53) 56),(R Z4330 u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z5729 u103 103) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z7334 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z3182 u46 46) u64 64),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5095 u91 91) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u118 118),(R Z6739 u95 95),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,(R Z7675 u47 47),Z2187,Z2187⟩,Z3633⟩,⟨⟨(R u68 Z372 68),(R Z5285 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z6933,Z1338,Z1338⟩,(R u79 Z2440 79),Z3863⟩,⟨⟨Z607,(R Z5476 u91 91),Z607,Z607⟩,⟨(R u1 Z1663 1),(R Z7139 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u56 Z2884 56) u64 64),(R (R Z4546 u103 103) u126 126)⟩,⟨⟨Z911,(R Z5769 u112 112),Z911,Z911⟩,⟨(R u102 Z1959 102),(R (R Z7392 u46 46) u47 47),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3355,(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5163 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1176 u95 95),Z6771,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2233,(R (R Z7737 u46 46) u95 95),Z2233,Z2233⟩,Z3716⟩,⟨⟨(R u65 Z428 65),(R Z5333 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1410,Z6996,Z1410,Z1410⟩,Z2623,(R Z3984 u78 78)⟩,⟨⟨Z666,(R (R Z5540 u103 103) u126 126),Z666,Z666⟩,⟨(R u114 (R u102 Z1750 102) 114),(R Z7198 u46 46),(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z4595 u112 112)⟩,⟨⟨(R u4 Z976 4),(R Z5818 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u56 Z2036 56),(R Z7449 u46 46),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3425,(R Z4817 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4869 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z6453,Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z7557 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3531⟩,⟨⟨Z228,(R Z5217 u91 91),Z228,Z228⟩,⟨(R u121 Z1268 121),Z6821,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,(R Z7838 u46 46),Z2264,Z2264⟩,Z3762⟩,⟨⟨Z523,(R Z5390 u112 112),Z523,Z523⟩,⟨(R (R Z1497 u95 95) u125 125),Z7069,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u53 Z2722 53),(R Z4243 u124 124)⟩,⟨⟨Z771,(R Z5709 u103 103),Z771,Z771⟩,⟨(R u4 Z1833 4),Z7296,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3072,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5070 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z6653,Z1088,Z1088⟩,⟨Z2174,(R Z7620 u47 47),Z2174,Z2174⟩,Z3586⟩,⟨⟨(R u4 Z341 4),(R (R Z5265 u103 103) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z6874 u46 46),Z1317,Z1317⟩,Z2325,Z3829⟩,⟨⟨(R u68 Z577 68),(R (R Z5456 u91 91) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1537 96),Z7107,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u56 (R u53 Z2809 53) 56),Z4401⟩,⟨⟨Z864,(R (R (R Z5736 u103 103) u112 112) u126 126),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z7350 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u128 (R u127 Z3245 127) 128),(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5107,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z6744 u46 46),Z1132,Z1132⟩,⟨Z2198,Z7691,Z2198,Z2198⟩,Z3642⟩,⟨⟨Z384,(R Z5293 u112 112),Z384,Z384⟩,⟨Z1344,(R Z6942 u46 46),Z1344,Z1344⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3873⟩,⟨⟨(R u79 Z639 79),(R (R Z5485 u91 91) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1700 65),(R Z7160 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2917 57),Z4554⟩,⟨⟨Z932,(R Z5781 u126 126),Z932,Z932⟩,⟨(R (R u102 Z1971 102) u118 118),Z7417,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3375,(R (R Z4797 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5175 u112 112) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),Z6780,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2238,(R Z7759 u46 46),Z2238,Z2238⟩,Z3722⟩,⟨⟨Z440,(R Z5363 u103 103),Z440,Z440⟩,⟨(R Z1420 u32 32),(R Z7024 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2645,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u79 Z732 79),(R Z5548 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1782,Z7238,Z1782,Z1782⟩,(R u57 Z2952 57),(R Z4611 u124 124)⟩,⟨⟨(R u4 Z984 4),(R Z5830 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z7458 u47 47) u95 95),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3451,(R (R Z4823 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4876 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R Z6519 u46 46),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2151,(R Z7575 u47 47),Z2151,Z2151⟩,Z3547⟩,⟨⟨(R u102 Z264 102),Z5225,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 Z1280 121),(R Z6835 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R (R Z7849 u46 46) u47 47),Z2272,Z2272⟩,Z3787⟩,⟨⟨Z546,(R Z5398 u112 112),Z546,Z546⟩,⟨Z1505,(R Z7073 u95 95),Z1505,Z1505⟩,(R u53 Z2732 53),Z4274⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5715 u103 103) u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),Z7300,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3077 u64 64),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5081 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z6727 u46 46),Z1103,Z1103⟩,⟨Z2178,Z7641,Z2178,Z2178⟩,Z3594⟩,⟨⟨(R u4 Z351 4),(R Z5270 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,(R Z6892 u95 95),Z1326,Z1326⟩,(R Z2342 u125 125),Z3837⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z7119 u95 95),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,(R u53 Z2822 53),(R Z4513 u103 103)⟩,⟨⟨Z892,Z5753,Z892,Z892⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7358 u46 46),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z3323,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5113 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z6755 u95 95),Z1146,Z1146⟩,⟨Z2216,(R (R Z7701 u46 46) u95 95),Z2216,Z2216⟩,Z3680⟩,⟨⟨(R u1 Z395 1),(R Z5305 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,(R Z6967 u46 46),Z1358,Z1358⟩,(R u57 (R u53 Z2524 53) 57),Z3877⟩,⟨⟨Z653,(R (R (R Z5492 u91 91) u112 112) u126 126),Z653,Z653⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7168 u46 46),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u57 Z2928 57),Z4569⟩,⟨⟨Z941,(R Z5793 u124 124),Z941,Z941⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z7431 u47 47),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3388,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5197 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u56 Z1195 56),(R Z6784 u95 95),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2242,(R (R Z7783 u46 46) u95 95),Z2242,Z2242⟩,Z3732⟩,⟨⟨Z464,(R Z5368 u103 103),Z464,Z464⟩,⟨Z1447,(R Z7049 u46 46),Z1447,Z1447⟩,(R Z2660 u113 113),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u79 Z738 79),(R Z5556 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1805,(R Z7248 u95 95),Z1805,Z1805⟩,(R u121 (R u114 Z2981 114) 121),(R Z4621 u112 112)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2091 57),Z7477,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3470,(R (R Z4851 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4884 u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z6545,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2162 u46 46),(R Z7584 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3566⟩,⟨⟨(R Z302 u15 15),Z5230,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1300,(R Z6845 u47 47),Z1300,Z1300⟩,(R (R Z2293 u112 112) u124 124),Z3795⟩,⟨⟨(R u4 Z555 4),(R Z5410 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R Z7078 u46 46),Z1509,Z1509⟩,(R u117 Z2745 117),Z4294⟩,⟨⟨(R u1 Z814 1),(R (R Z5722 u103 103) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R Z7316 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5091 u91 91) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z6735,Z1114,Z1114⟩,⟨Z2183,(R Z7648 u46 46),Z2183,Z2183⟩,Z3609⟩,⟨⟨(R u68 Z365 68),(R Z5278 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z6919,Z1331,Z1331⟩,(R Z2347 u125 125),Z3859⟩,⟨⟨(R u68 Z592 68),(R (R Z5470 u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7128 u95 95),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u56 Z2878 56),(R Z4536 u103 103)⟩,⟨⟨Z901,(R Z5759 u126 126),Z901,Z901⟩,⟨(R u102 Z1952 102),Z7371,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3341,(R (R Z4784 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5154 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,Z6767,Z1161,Z1161⟩,⟨Z2222,(R Z7724 u47 47),Z2222,Z2222⟩,Z3707⟩,⟨⟨(R u65 Z421 65),(R Z5322 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1397,(R Z6978 u46 46),Z1397,Z1397⟩,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R Z3977 u78 78)⟩,⟨⟨Z658,(R Z5533 u103 103),Z658,Z658⟩,⟨(R u102 Z1743 102),Z7189,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u121 Z2934 121),(R Z4582 u126 126)⟩,⟨⟨(R Z968 u91 91),(R (R Z5800 u112 112) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2001 u47 47),(R Z7441 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3418,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5203,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R Z6789 u46 46),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2248,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2248,Z2248⟩,Z3738⟩,⟨⟨Z490,Z5377,Z490,Z490⟩,⟨Z1469,Z7057,Z1469,Z1469⟩,(R u56 Z2671 56),(R Z4184 u126 126)⟩,⟨⟨(R u79 Z746 79),(R Z5564 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1816 u103 103),(R (R Z7261 u46 46) u95 95),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z3002 57),(R Z4639 u124 124)⟩,⟨⟨(R u68 Z1006 68),Z6129,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2112 121),(R Z7484 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3477,(R (R (R Z4857 u78 78) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4865 u78 78) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z6329,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),(R Z7528 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3501⟩,⟨⟨(R u65 Z218 65),(R Z5213 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z6809 u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,(R Z7824 u47 47),Z2255,Z2255⟩,Z3759⟩,⟨⟨(R Z514 u15 15),Z5385,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1479,Z7062,Z1479,Z1479⟩,(R Z2690 u50 50),Z4234⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z5579 u126 126),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z7287 u46 46) u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u127 (R u121 Z3036 121) 127),(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z6581 u95 95),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2169,Z7595,Z2169,Z2169⟩,Z3582⟩,⟨⟨(R u4 Z335 4),(R Z5260 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z6865 u46 46),Z1311,Z1311⟩,(R (R Z2319 u46 46) u47 47),Z3826⟩,⟨⟨(R u4 Z564 4),(R (R Z5429 u91 91) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1520,Z7097,Z1520,Z1520⟩,(R u53 Z2762 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u65 Z849 65),(R (R Z5730 u103 103) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),(R Z7339 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z3183 u46 46),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5099 u91 91) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u118 118),Z6740,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,(R Z7679 u47 47),Z2188,Z2188⟩,Z3635⟩,⟨⟨(R u68 Z373 68),Z5287,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,Z6934,Z1339,Z1339⟩,(R u127 (R u79 Z2443 79) 127),Z3864⟩,⟨⟨Z609,(R (R Z5478 u91 91) u124 124),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R Z7141 u46 46) u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u56 Z2885 56) u64 64),(R (R Z4547 u103 103) u126 126)⟩,⟨⟨Z917,(R (R Z5771 u112 112) u124 124),Z917,Z917⟩,⟨(R u102 Z1961 102),(R Z7407 u46 46),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3357,(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5165 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1177 u95 95),Z6773,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2234,(R (R Z7738 u47 47) u95 95),Z2234,Z2234⟩,Z3718⟩,⟨⟨(R u65 Z430 65),Z5335,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R Z6997 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2634,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z669,Z5543,Z669,Z669⟩,⟨(R u114 (R u102 Z1755 102) 114),Z7217,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,(R u57 Z2947 57),Z4604⟩,⟨⟨(R u4 Z978 4),(R (R Z5820 u112 112) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u56 Z2038 56),(R Z7450 u47 47),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3427,(R Z4818 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4871 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z6473,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2131,Z7567,Z2131,Z2131⟩,Z3540⟩,⟨⟨Z249,(R (R Z5219 u91 91) u124 124),Z249,Z249⟩,⟨(R u121 Z1270 121),Z6823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2266,(R (R Z7843 u46 46) u47 47),Z2266,Z2266⟩,Z3763⟩,⟨⟨(R u79 Z526 79),Z5392,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1498 u125 125),Z7070,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u53 Z2724 53),(R Z4246 u126 126)⟩,⟨⟨Z773,(R (R Z5710 u103 103) u112 112),Z773,Z773⟩,⟨(R u4 Z1834 4),Z7297,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3073 u64 64),(R (R Z4721 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5071 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z6673 u46 46),Z1093,Z1093⟩,⟨Z2175,Z7621,Z2175,Z2175⟩,Z3589⟩,⟨⟨(R u4 Z345 4),(R (R Z5266 u103 103) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R (R Z6878 u46 46) u47 47),Z1319,Z1319⟩,Z2328,Z3830⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1551 u78 78) u126 126),Z7112,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u56 (R u53 Z2810 53) 56),Z4403⟩,⟨⟨Z885,(R (R Z5744 u103 103) u124 124),Z885,Z885⟩,⟨(R u53 Z1887 53),(R Z7353 u95 95),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R (R Z4773 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5108 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z6745 u47 47),Z1134,Z1134⟩,⟨(R Z2210 u47 47),Z7692,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3644⟩,⟨⟨Z387,(R (R Z5295 u112 112) u124 124),Z387,Z387⟩,⟨Z1346,(R Z6943 u47 47),Z1346,Z1346⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3874⟩,⟨⟨(R u79 Z640 79),(R (R Z5486 u91 91) u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1703 65),(R Z7163 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2918 57),Z4558⟩,⟨⟨Z935,(R (R Z5786 u124 124) u126 126),Z935,Z935⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z7419 u46 46),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3376,(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z5176 u112 112) u126 126),Z175,Z175⟩,⟨Z1182,Z6781,Z1182,Z1182⟩,⟨Z2239,(R Z7760 u47 47),Z2239,Z2239⟩,Z3726⟩,⟨⟨Z459,(R Z5364 u103 103),Z459,Z459⟩,⟨(R u96 Z1431 96),(R Z7028 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2648,(R Z4032 u78 78)⟩,⟨⟨(R u79 Z733 79),(R Z5549 u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1788,Z7242,Z1788,Z1788⟩,(R u57 Z2953 57),(R Z4612 u124 124)⟩,⟨⟨(R u4 Z986 4),(R (R Z5835 u124 124) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,Z7474,Z2083,Z2083⟩,Z3456,(R (R Z4824 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4878 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R Z6533 u95 95),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2157 u46 46),Z7576,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3550⟩,⟨⟨(R u102 Z270 102),Z5226,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1282 u91 91),(R Z6839 u95 95),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2289 u112 112) u124 124),Z3789⟩,⟨⟨(R u4 Z548 4),(R (R Z5400 u112 112) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,Z7074,Z1506,Z1506⟩,(R u53 Z2735 53),Z4278⟩,⟨⟨(R Z784 u32 32),(R Z5717 u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1848 68),Z7301,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z3078 u64 64),(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5085 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z6728 u47 47),Z1105,Z1105⟩,⟨Z2179,(R Z7643 u95 95),Z2179,Z2179⟩,Z3595⟩,⟨⟨(R u4 Z352 4),Z5272,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z6895,Z1328,Z1328⟩,(R Z2344 u125 125),Z3840⟩,⟨⟨(R u68 Z587 68),(R Z5465 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7122,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u127 (R u117 Z2843 117) 127),(R Z4514 u103 103)⟩,⟨⟨Z895,(R Z5754 u112 112),Z895,Z895⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z7359 u47 47),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,Z3331,(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5139 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z6760 u46 46),Z1151,Z1151⟩,⟨Z2219,(R (R Z7702 u47 47) u95 95),Z2219,Z2219⟩,Z3682⟩,⟨⟨(R u1 Z398 1),(R (R Z5310 u124 124) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z6968 u47 47),Z1363,Z1363⟩,(R u57 (R u53 Z2525 53) 57),Z3878⟩,⟨⟨Z654,(R (R Z5501 u91 91) u126 126),Z654,Z654⟩,⟨(R Z1736 u50 50),Z7175,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u57 Z2929 57),Z4570⟩,⟨⟨(R Z964 u91 91),(R Z5794 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1978,Z7438,Z1978,Z1978⟩,Z3412,(R (R Z4805 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z5198,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u56 Z1198 56),Z6785,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2243,(R (R Z7784 u47 47) u95 95),Z2243,Z2243⟩,Z3733⟩,⟨⟨Z476,(R (R Z5370 u103 103) u124 124),Z476,Z476⟩,⟨Z1449,Z7053,Z1449,Z1449⟩,(R Z2661 u113 113),Z4136⟩,⟨⟨(R u79 Z740 79),(R Z5557 u126 126),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1813 u103 103),Z7251,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2982 121),(R Z4623 u112 112)⟩,⟨⟨(R u68 Z999 68),(R (R Z5866 u124 124) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2093 57),(R Z7479 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3471,(R (R (R Z4852 u78 78) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z6549,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2163,Z7586,Z2163,Z2163⟩,Z3570⟩,⟨⟨(R u79 Z315 79),(R Z5232 u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1302,(R (R Z6852 u46 46) u95 95),Z1302,Z1302⟩,(R (R Z2294 u112 112) u124 124),Z3799⟩,⟨⟨(R u4 Z557 4),(R (R Z5415 u124 124) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,(R Z7079 u47 47),Z1510,Z1510⟩,(R u117 Z2751 117),(R Z4302 u124 124)⟩,⟨⟨Z833,(R (R Z5723 u103 103) u126 126),Z833,Z833⟩,⟨(R u68 Z1857 68),Z7320,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3179 u46 46) u64 64),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5092 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z6736,Z1119,Z1119⟩,⟨Z2184,(R Z7649 u47 47),Z2184,Z2184⟩,Z3613⟩,⟨⟨(R u68 Z366 68),Z5280,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z6920,Z1335,Z1335⟩,(R u102 Z2379 102),Z3860⟩,⟨⟨Z599,(R (R Z5471 u91 91) u126 126),Z599,Z599⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7131,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R (R u56 Z2880 56) u64 64),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u114 Z903 114),(R Z5761 u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u102 Z1954 102),Z7377,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3351,(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5155 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z6768,Z1165,Z1165⟩,⟨Z2224,(R (R Z7727 u46 46) u47 47),Z2224,Z2224⟩,Z3708⟩,⟨⟨(R u65 Z422 65),(R (R Z5324 u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,(R Z6979 u47 47),Z1398,Z1398⟩,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R Z3979 u78 78)⟩,⟨⟨Z660,(R (R Z5535 u103 103) u112 112),Z660,Z660⟩,⟨(R u114 (R u102 Z1744 102) 114),Z7191,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,(R u121 Z2937 121),Z4589⟩,⟨⟨(R Z969 u91 91),(R Z5808 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2002 u47 47),(R Z7444 u95 95),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3420,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5205 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1222 96),(R Z6790 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2249,(R (R Z7794 u47 47) u95 95),Z2249,Z2249⟩,Z3739⟩,⟨⟨(R Z491 u78 78),(R Z5379 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1470,Z7058,Z1470,Z1470⟩,(R u56 Z2672 56),Z4190⟩,⟨⟨(R u79 Z749 79),(R Z5567 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1817 u103 103),(R (R Z7262 u47 47) u95 95),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z3003 57),(R Z4653 u112 112)⟩,⟨⟨(R u68 Z1008 68),(R Z6153 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2115 121),(R Z7513 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3489,(R Z4859 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21046 ok21046)
