import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30792 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 1319057) (lf 1035947770123173978) (lf 1319057) (lf 1319057)) (node (lf 11953832472922519257092) (lf 9372026973210245202010) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8781695141208057757862) (lf 1153025967741452302) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1384593) (lf 3408231) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 14631026778) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 846759199962005526) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1153030366324899862) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 138549069406332) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 8855256909476329340980) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 1022424879364341808) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 6936804524210208047140) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 927843786880041018) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 126456320278586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089167) (lf 5903597691702104670220) (lf 2089167) (lf 2089167)) (node (lf 17249067255) (lf 8117423177522647384120) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 1144052852877934716) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 846753702403866636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 7674584206371291693076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567661961230) (lf 1135033560538775654) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8117504253868195217548) (lf 1022438072027676698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 1153030366593335322) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 126452897726508) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 8486430114392524308532) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1022435875017654328) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 6936804525309719674918) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 13690830855) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 131955086458956) (lf 16980091061) (lf 16980091061)) (node (lf 2105553) (lf 7674638245168773726220) (lf 2105553) (lf 2105553)) (node (lf 3416479) (lf 1153029269363392572) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3260743) (lf 1351813) (lf 1351813)) (node (lf 1035927981128999046) (lf 1026919681690992692) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436416069) (lf 846754801915494414) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 7969840197942238478356) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16107577488) (lf 1080966172666970156) (lf 16107577488) (lf 16107577488)) (node (lf 14027448519) (lf 140752723378208) (lf 14027448519) (lf 14027448519)) (node (lf 141303419117745) (lf 7674674284960909033504) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1022438074309378108) (lf 1794139) (lf 1794139)) (node (lf 1693418338057388088) (lf 8117396151526836600880) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14832607381) (lf 1135020364855738446) (lf 14832607381) (lf 14832607381)) (node (lf 140200551833759) (lf 8043744299713359953998) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876195) (lf 6789068429939049660430) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 1153035866970128452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3277145) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 1135009371282964538) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1022413882368851988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 1153012774138593302) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 102265185673274) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 16912449580) (lf 12550824099) (lf 12550824099)) (node (lf 14027448525) (lf 1022418281623388198) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 8560181050895361425440) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 927841587856785462) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 9371972910223507357750) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 140752723673156) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675216444) (lf 1153030368069730352) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421577519247) (lf 16107044869) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969646010416) (lf 131956697071716) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8707908163813707907236) (lf 7674584203072756809742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244315)))) (node (node (node (node (lf 548871) (lf 3408175) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 9371981942711529554020) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 1153040261392826382) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3260777) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 16912728188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1022431474689376278) (lf 44535388872717) (lf 44535388872717)) (node (lf 925807) (lf 1153042460952985622) (lf 925807) (lf 925807))) (node (node (lf 12013707411) (lf 98965106622508) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 102266661453876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 1022438073504071728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 1153022670682914852) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 981886982408585274) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 9298140900131284402234) (lf 4094124077) (lf 4094124077)) (node (lf 17114521807) (lf 6051198665889813790732) (lf 17114521807) (lf 17114521807)) (node (lf 17114718399) (lf 1153030368606601272) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 113260301500460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1022431474018287628) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992019110461608) (lf 7010555462912068419604) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1144052854421438588) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 1022408385615937568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 6789149504627947126816) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256632912558071889926) (lf 138546786959365) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 126455917625396) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 140752723574840) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 8560136018197622521894) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 1035940073541779532) (lf 14832328853) (lf 14832328853)) (node (lf 516155) (lf 9298122895628379537484) (lf 516155) (lf 516155)) (node (lf 17248788697) (lf 7010591487311040937996) (lf 17248788697) (lf 17248788697)) (node (lf 3383707) (lf 1153042463503122492) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3457359) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 1144013272002838580) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1022425976594284558) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1153030366190682132) (lf 1941731) (lf 1941731))) (node (node (lf 927828394321764486) (lf 3408255) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3691421747) (lf 1026932871938015276) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 846766896543399972) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107209818288) (lf 7010609512704666730528) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 981883683873701940) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 8855355989767643299894) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388745191309338) (lf 140752723607612) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007707) (lf 7305757426680649449520) (lf 1007707) (lf 1007707))) (node (node (lf 990895282853200020) (lf 14630469637) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650796044446) (lf 9298194954321929224270) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 6124994650483552600078) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7969930297422576746566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3391835) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 981896879556739148) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1022424877485293588) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 7674638250666331865110) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 1294341) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 1144031961552699436) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 1022424878693253158) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 8560262115688654241824) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 963870384875814966) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 9372080996614564446262) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 1044959921408114758) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 8560280138883256778800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671579279) (lf 16912539772) (lf 10671579279) (lf 10671579279)) (node (lf 1441184869865881632) (lf 138553901154406) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731273252903) (lf 8117315068041846112270) (lf 57731273252903) (lf 57731273252903)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1135032459483644004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 138001326563388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 6789077440436839301140) (lf 7047274537) (lf 7047274537))) (node (node (lf 1812045835) (lf 3457387) (lf 1812045835) (lf 1812045835)) (node (lf 3288686607) (lf 1144031963700510806) (lf 3288686607) (lf 3288686607)) (node (lf 112713566560397) (lf 1022405086678351898) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 7010555466210603302938) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 113258757996588) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9371783757939645825076) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 140749300523056) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 7674728330355460833316) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 1135009369000722437) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144034166482518174) (lf 7674566187574735667212) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 17249067249) (lf 8560262128882793775160) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691323431) (lf 131951999451180) (lf 3691323431) (lf 3691323431)) (node (lf 8486466154191170060422) (lf 140752723214348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 7010591491709087449108) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797105876965343236) (lf 3473785) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672361) (lf 12080021548) (lf 62125695672361) (lf 62125695672361)) (node (lf 43435743043599) (lf 1022420480244023328) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191877809) (lf 7010555469509138186272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777044238822162438) (lf 139646903238700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 9298122882434240004148) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1022424880169648188) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 1153030367398641702) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805747853) (lf 13825515598) (lf 10805747853) (lf 10805747853)) (node (lf 1040447) (lf 8855473095452583051340) (lf 1040447) (lf 1040447)) (node (lf 14564335777) (lf 1153024868095590412) (lf 14564335777) (lf 14564335777)) (node (lf 3260681) (lf 1153030369009254462) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1080963976731164726) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1022438071222370318) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 6789095455934860443670) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 1026933971449659436) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 936838889090973732) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 7305766425083811184672) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 1080962874132037639) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 119858981978166) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 1022431477373730878) (lf 14698569883) (lf 14698569883)) (node (lf 2056411) (lf 7674701315354766327856) (lf 2056411) (lf 2056411))) (node (node (lf 88521357615255) (lf 15301640197) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228358177) (lf 131955757547606) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 7969669057857863204878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 1153042464174211142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3195229) (lf 1253511) (lf 1253511)) (node (lf 368683) (lf 1135019266887614540) (lf 368683) (lf 368683)) (node (lf 13758980235) (lf 1022435872601735188) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 7674674279463350894614) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 117658348462166) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 1144039658134208556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 1022438072832983078) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 1080963975053443126) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 9298077849736501100602) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 1044959922079203408) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 7674692312553558081592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819095703) (lf 17046757502) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 7674638246268285353998) (lf 135805726957799) (lf 135805726957799)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1144040758115811430) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022405085738827788) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 7969714097152671875092) (lf 7584161865) (lf 7584161865))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 1035953269224816740) (lf 2886000655) (lf 2886000655)) (node (lf 121510062301325) (lf 1022420479841370138) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 7969822186842263846938) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 117656804573228) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 8412634130898297126964) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1022421581366280248) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040503) (lf 6789194543922755797030) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868939) (lf 1144016568994218042) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570810925) (lf 117661435084876) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810593) (lf 1153011673955860492) (lf 1810593) (lf 1810593)) (node (lf 3187075) (lf 1153049060304551992) (lf 3187075) (lf 3187075)))) (node (node (node (lf 303109) (lf 3293509) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 837768497341087796) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 8560117993903508357140) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 7583703081) (lf 1144013269854748716) (lf 7583703081) (lf 7583703081)) (node (lf 12322920481182758518798) (lf 1022431475360464928) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057660081) (lf 1153018272367902752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 837768495663366196) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 9371972909123995729972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1022431477239513148) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 7010591507102250238000) (lf 7047159865) (lf 7047159865))) (node (node (lf 14832377997) (lf 1026933973798649934) (lf 14832377997) (lf 14832377997)) (node (lf 8523341879) (lf 126457662455886) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 1153040261258608652) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204807) (lf 3473751) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 12483543098) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1022399588717477908) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 7969714098252183502870) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 139647037456389) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 14630469676) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 1022438072698765348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 1153025968949411872) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1144013270325116980) (lf 3825475609) (lf 3825475609)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605901) (lf 1022431477776384068) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 1153025970023153712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 105014166282391) (lf 15435874309) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094107697) (lf 131956025983066) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644005) (lf 6789122473134578204686) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 1153049061915164752) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3424613) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 1035941174596911182) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1022401787874983958) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 1153024868766679062) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 125354929872996) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1144046255204073516) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 846773493613166640) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7674638258362913259556) (lf 1859795) (lf 1859795))) (node (node (lf 1270046982567772170) (lf 1144014369836744758) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911211163) (lf 8855364999165921312826) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794207) (lf 140752723837016) (lf 1794207) (lf 1794207)) (node (lf 14093884496544902529086) (lf 7231979461982978293816) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 158331889188880) (lf 1080981567239487574) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161633475) (lf 9371981935014948159574) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7674674275065304383502) (lf 131407143297191) (lf 131407143297191)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1080983766262743130) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9372081016405773746266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1153029266276384782) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646737) (lf 3424615) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 15302115428) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 1022420479572934678) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 7969930271034297679894) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 139648581017726) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 9371765743541136310324) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1022425978875985968) (lf 14430134419) (lf 14430134419)) (node (lf 1024117) (lf 7231952429390097743908) (lf 1024117) (lf 1024117))) (node (node (lf 10671579275) (lf 12483338298) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 131953878499386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1695903) (lf 6493893502061884063756) (lf 1695903) (lf 1695903)) (node (lf 17249067247) (lf 8560145035292481929272) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 98966650126380) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1022420478901846028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 8560027921910960783380) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567259275278) (lf 1144040759793533030) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8707800064226900869260) (lf 1044959918455324698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 1153035864151556122) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 131950321729580) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 9298086853637220974644) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1022438074040942648) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 7010591501604692099110) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832378011) (lf 13691314252) (lf 14832378011) (lf 14832378011)) (node (lf 138551150198964) (lf 138552156323916) (lf 138551150198964) (lf 138551150198964)) (node (lf 1712289) (lf 8117360102938608271372) (lf 1712289) (lf 1712289)) (node (lf 3482023) (lf 1153030368875036732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 3293511) (lf 1613957) (lf 1613957)) (node (lf 1035927981061849222) (lf 1035926880945750068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 1022420479036063758) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1153024868632461332) (lf 811051) (lf 811051))) (node (node (lf 711647915559436422) (lf 3539325) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131953274978448) (lf 1144016568389681196) (lf 131953274978448) (lf 131953274978448)) (node (lf 131405666967751) (lf 1022408385884373028) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107210014928) (lf 7969822190140798730272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026202252887867526) (lf 12080021511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 7600896327959819272246) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278171) (lf 1044938474623098940) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693417238545760312) (lf 8560118009296671146032) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14832607373) (lf 1144027564110495822) (lf 14832607373) (lf 14832607373)) (node (lf 105015844192414) (lf 9298122896727891165262) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892579) (lf 8559955861018387841038) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 8560262135479863541828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3293529) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 927853684028194892) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 6789194535126662774806) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 102265185689658) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 17046683692) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 846767996055027750) (lf 132505178595533) (lf 132505178595533)) (node (lf 111830139851395718072385586) (lf 1153030366995988512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 12214902838) (lf 12416393367) (lf 12416393367)) (node (lf 101717040758936) (lf 8855473083357955145782) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810651) (lf 1022431477910601798) (lf 1810651) (lf 1810651)) (node (lf 14020088513050138345532) (lf 8117504237917893689392) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014032031895) (lf 16107217008) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969646010400) (lf 138553766936676) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003056068993060733092) (lf 8560027918612425900046) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178785)))) (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1080989263820882020) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 9372026978707803340900) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274597) (lf 1153042460416114702) (lf 7047274597) (lf 7047274597))) (node (node (lf 7379454317793767374980) (lf 3342697) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 17046945918) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 1022435872735952918) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735143) (lf 1153049058022850582) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 100064484048940) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 8412553066105004310580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1044959919931719728) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 7674692301558441803812) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 1026922978548154426) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 8855464078357723643962) (lf 8389107771) (lf 8389107771)) (node (lf 14430101663) (lf 7674512144379207122956) (lf 14430101663) (lf 14430101663)) (node (lf 9445881521099734106302) (lf 8117504242315940200504) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 1294380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 1022435872064864268) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 7231916391796985692180) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 401449) (lf 837768490630152236) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 1022413883174158368) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 7969741125347505913888) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10256777027746147745798) (lf 138547391594540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 131953475846196) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 855787289937690684) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 1153024869840420902) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845197) (lf 1135019265209892940) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 9298140910026889052236) (lf 8523341883) (lf 8523341883)) (node (lf 14832836769) (lf 7231952416195958210572) (lf 14832836769) (lf 14832836769)) (node (lf 3178761) (lf 1153049060572987452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 837769596852715574) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 936826794463068174) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1153035863748902932) (lf 1941707) (lf 1941707))) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3959857203) (lf 1080976068271767596) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 1022420480512458788) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 7674692299359418548256) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 9371864823832450269238) (lf 3825655833) (lf 3825655833)) (node (lf 104576584816600607743361050) (lf 140754334220348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 7674692308155511570480) (lf 1007675) (lf 1007675))) (node (node (lf 990895282853200012) (lf 14630821978) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139650796011678) (lf 119861129461846) (lf 139650796011678) (lf 139650796011678)) (node (lf 57731139018789) (lf 6493929531958414721038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1026932875830526028) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1022425976996937748) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1153018271696814102) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 1294469) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1080983764853276716) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 1022425978204897318) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 1153040262600785952) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353229) (lf 140750776721478) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 1153042462697816112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 139653412798566) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1153012773601722382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1022395190134030348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161893) (lf 6789122476433113088020) (lf 7584161893) (lf 7584161893))) (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (node (lf 4228259879) (lf 1080983767940464730) (lf 4228259879) (lf 4228259879)) (node (lf 121510062301381) (lf 1022407285701640218) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 1153018271965249562) (lf 1040495) (lf 1040495))) (node (node (lf 12013756563) (lf 360453) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 7600977391653600460852) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 140754334122032) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 1153030367264423972) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 113263388508236) (lf 4094074925) (lf 4094074925)) (node (lf 1810649) (lf 1153009474932572172) (lf 1810649) (lf 1810649)) (node (lf 17249050865) (lf 1153040264211398712) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 6912663591) (lf 138549069316140) (lf 6912663591) (lf 6912663591)) (node (lf 8486466157489772093574) (lf 1022398488803180558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7231952420594004721684) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1035926877187244076) (lf 3288702993) (lf 3288702993)) (node (lf 12322920481182758551622) (lf 1022421579755667488) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419347177) (lf 7674638256163890004000) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985504407) (lf 139647037456428) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 9298140896832749518900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 891816086956720188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1153035864956862502) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894357) (lf 13825531982) (lf 12684894357) (lf 12684894357)) (node (lf 4228341815) (lf 9372081008709192351820) (lf 4228341815) (lf 4228341815)) (node (lf 17248755873) (lf 1153025967607234572) (lf 17248755873) (lf 17248755873)) (node (lf 3293449) (lf 1153035866567475262) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1135007172259708982) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1044959917650018318) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 6789122477532624715798) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 8925839367) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 1035941170838618156) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1022431475628900388) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 7674701306558673305632) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 1080962875676033076) (lf 2214797333) (lf 2214797333)) (node (lf 466985) (lf 125356540198966) (lf 466985) (lf 466985)) (node (lf 14698504347) (lf 1044959920871243838) (lf 14698504347) (lf 14698504347)) (node (lf 2056379) (lf 7969849220534656024624) (lf 2056379) (lf 2056379))) (node (node (lf 88521357615247) (lf 15301910628) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325425) (lf 138552827412566) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1153003977508569102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 1153049061244076102) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3277149) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 1144026466142371916) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1022438071625023508) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 7969822184643240591382) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 117658348478550) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 1080990361923141676) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1044959919260631078) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 1153012775078117412) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 1080963975187660854) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 113262180548666) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794263) (lf 140752723771472) (lf 1794263) (lf 1794263)) (node (lf 9335178535360133824700) (lf 7969840217733447778360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819095695) (lf 981902375571374166) (lf 12819095695) (lf 12819095695)) (node (lf 14161584323) (lf 9298140915524447191126) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 8117360104038119899150) (lf 131407277777095) (lf 131407277777095)) (lf 3260709)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1144040758250029158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 1022408384273760268) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 1153009475469443092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 4228210703) (lf 1080989265498603620) (lf 4228210703) (lf 4228210703)) (node (lf 121509793800333) (lf 1022424877887946778) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 1153022670011826202) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243006692703223812) (lf 119855827861548) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855654) (lf 8855355988668131672116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 1022424879901212728) (lf 14564384967) (lf 14564384967)) (node (lf 974951) (lf 8117360117232259432486) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 927853682484691020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 119860458373196) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 6789194529629104635916) (lf 1777873) (lf 1777873)) (node (lf 3195139) (lf 7674701321951836094524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3342661) (lf 565253) (lf 565253)) (node (lf 819747502366670982) (lf 918833290633904180) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436416071) (lf 1022408384407977998) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1153022669609173012) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 3416479) (lf 13758505101) (lf 13758505101)) (node (lf 11879645328) (lf 12214255660) (lf 11879645328) (lf 11879645328)) (node (lf 114912858300615) (lf 1022435873407041568) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 6936804522011184791584) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532435) (lf 837768495797583924) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 8855473082258443518004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549287205854838808) (lf 972880880249536572) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1693418338862825560) (lf 7231952435987167510576) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14832607393) (lf 1035941173053407310) (lf 14832607393) (lf 14832607393)) (node (lf 105015911309471) (lf 131955220676686) (lf 105015911309471) (lf 105015911309471)) (node (lf 843875) (lf 1153042460281896972) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3178841) (lf 335879) (lf 335879)) (node (lf 11342766245) (lf 981886983952089146) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1022401787740766228) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1153009475603660822) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 10604306476) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 15301640236) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 1044959919126413348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 1153029267484344352) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1144013270459334708) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 8855419040162426601526) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 191321265094732) (lf 1022435875822960708) (lf 191321265094732) (lf 191321265094732)) (node (lf 68726792364093) (lf 7674728336952530599984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (node (lf 4094107681) (lf 138553095848026) (lf 4094107681) (lf 4094107681)) (node (lf 128108474179749) (lf 7010483402019495477262) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 1153042465382170712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3457381) (lf 1384581) (lf 1384581)) (node (lf 102266058326154) (lf 1080977170870698062) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698504331) (lf 1022405086409916438) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1153025968278323222) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 126454441500774) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1144052852273938476) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1022420481317765168) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8117360116132747804708) (lf 1859763) (lf 1859763))) (node (node (lf 1270064574753816586) (lf 1144014369970962486) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029098) (lf 9298086856935755857978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1761487) (lf 1044959922884509788) (lf 1761487) (lf 1761487)) (node (lf 1720444884832141374) (lf 7305766438277950718008) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805829777) (lf 1080981567373705302) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 8855464095949909688410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1153022669206519822) (lf 135805189808295) (lf 135805189808295)) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 90119) (lf 90119)) (node (lf 2617548835) (lf 1135026961925505114) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 8855473108646722584676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 1153030365788028942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384601) (lf 3457383) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 15436333158) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 1022424877619511318) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523751535) (lf 1153035863883120662) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 139648581034110) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7527109350565335220276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7674674287159932289060) (lf 958565) (lf 958565))) (node (node (lf 12550660251) (lf 963872583899070522) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 2089119) (lf 7674485122781442850828) (lf 2089119) (lf 2089119)) (node (lf 17249067199) (lf 1153025970560024632) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 810740302977712260) (lf 102265185058860) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821732469624815622) (lf 1022424876948422668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 6789149498030877360148) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3539315) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1135039058096914544) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 140752723329050) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 1153049058291286042) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 131948911886343) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 119858847760436) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 1044959920468590648) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 8560118003799113007142) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 1026932874152804428) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 2105505) (lf 1153018271025725452) (lf 2105505) (lf 2105505)) (node (lf 3514795) (lf 1153035866433257532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1080962877219536948) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1022421578547707918) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1153025968144105492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131953274978448) (lf 13690830892) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858267791) (lf 1022413883442593828) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014896) (lf 8117396142730743578656) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7896026205551489900678) (lf 12080701492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 9371783759039157452854) (lf 3825655849) (lf 3825655849)) (node (lf 51133398212635) (lf 1044959920737026108) (lf 51133398212635) (lf 51133398212635)) (node (lf 1024123) (lf 1153022671488221232) (lf 1024123) (lf 1024123))) (node (node (lf 846764701211852940) (lf 14362386518) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139650796044470) (lf 9298140911126400680014) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859779) (lf 1153002877996924942) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 1153040265016705092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3342681) (lf 335897) (lf 335897)) (node (lf 12416524453) (lf 13691502668) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 846758100450377748) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 6936768487716607623190) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 112160790339660) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1080981565829988396) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1022420480646676518) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 7969930276531855818784) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 12214919222) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 9371981917422762115126) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 1022435875957178438) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852565098911132447113276) (lf 1153035865627951152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (node (lf 1441185969645944864) (lf 139653278580836) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074083391570215076) (lf 1153011674090078222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)))) (node (node (node (node (lf 286731) (lf 3375413) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1080989263955099748) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9372081021903331885156) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161895) (lf 1153049057485979662) (lf 7584161895) (lf 7584161895))) (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1080981568917209174) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 1022438071759241238) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 6789122479731647971354) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 102263507337260) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 8855274923874838855732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 140749300326448) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 1153024869706203172) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 1026922978682372154) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 9371972912422530613306) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114521759) (lf 6493974566855176880140) (lf 17114521759) (lf 17114521759)) (node (lf 141304359002353) (lf 1153035866164822072) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 1026919682362613892) (lf 117658348077100) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7896134315035445444742) (lf 1022438071088152588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 7674638249566820237332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 401425) (lf 918833285130780716) (lf 401425) (lf 401425)) (node (lf 44535523139599) (lf 1022418281220735008) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074449) (lf 6789194540624220913696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546404981246148614) (lf 138546786959367) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430036119) (lf 1022421581634715708) (lf 14430036119) (lf 14430036119)) (node (lf 17114783975) (lf 8117423167627042734118) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328845) (lf 1135019265344110668) (lf 14832328845) (lf 14832328845)) (node (lf 516151) (lf 8486529206778466173004) (lf 516151) (lf 516151)) (node (lf 14832771233) (lf 1153022669072302092) (lf 14832771233) (lf 14832771233)) (node (lf 3211529) (lf 1153029269497610302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 12215107638) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1022431474152505358) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1153042460818767892) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1144026463994478636) (lf 3959873587) (lf 3959873587)) (node (lf 13893165199) (lf 1022424878559035428) (lf 13893165199) (lf 13893165199)) (node (lf 9445818463007429755056) (lf 7969840204539308245024) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214797335) (lf 1035926879402246196) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 8043708257722201391158) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 1022424880303865918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 8117414165925346115632) (lf 2072827) (lf 2072827))) (node (node (lf 990895282450497676) (lf 14630469639) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228358201) (lf 125358687682646) (lf 4228358201) (lf 4228358201)) (node (lf 64328745918533) (lf 6789077437138304417806) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227925) (lf 1153035867104346182) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 1035940075085283404) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 936830092997951508) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 6936804516513626652694) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 1294343) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 1135026961187029036) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579145) (lf 936839988602601510) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 1153042461624074272) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 1026920779659116598) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 8412634134196832010298) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810637) (lf 1022435876628267088) (lf 1810637) (lf 1810637)) (node (lf 9445872513900345131196) (lf 1153049059767681072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014031999119) (lf 17046741118) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 138554572243056) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 6789194530728616263694) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1135033558861054054) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 1022399588180606988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227497) (lf 7305631310497920057364) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 3288653839) (lf 1135026963469008986) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323589) (lf 1022418280818081818) (lf 130306155323589) (lf 130306155323589)) (node (lf 909391) (lf 7010591495007622332442) (lf 909391) (lf 909391))) (node (node (lf 14161240211) (lf 1089580) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 846777891659677752) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 138554908639412) (lf 1153035864822644772) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 102815008776331) (lf 1135009369000722439) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 7896134317226884448332) (lf 8389107765) (lf 8389107765)) (node (lf 1810641) (lf 7231862344203410636812) (lf 1810641) (lf 1810641)) (node (lf 141304291885296) (lf 8560280143281303289912) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 106501) (lf 3227973) (lf 106501) (lf 106501)) (node (lf 88859811120682653817520134) (lf 139648580960300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 1022399588314824718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 7674674278363839266836) (lf 893027) (lf 893027))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 1080962874132037676) (lf 7583703085) (lf 7583703085)) (node (lf 100949364581849158054887438) (lf 1022424878290599968) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057856721) (lf 7969786161343779700768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171548823) (lf 819754097153851444) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 8486529193584326639668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1022425979681292348) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153040263003439142) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832378005) (lf 963883579015348302) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705591) (lf 117661569302606) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248690337) (lf 1153029266142167052) (lf 17248690337) (lf 17248690337)) (node (lf 3326217) (lf 1153040264614051902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 1144014371514466358) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 140752723230734) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 7305631311597431685142) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 131950455947269) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 1135020364117164076) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 936838890701586468) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 7969849211738563002400) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 3825410069) (lf 3825410069)) (node (lf 466969) (lf 131953610063926) (lf 466969) (lf 466969)) (node (lf 9224362949183415074970) (lf 140752723623998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 8117423173124600873008) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 15301640199) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228325409) (lf 139652339056726) (lf 4228325409) (lf 4228325409)) (node (lf 130307766132933) (lf 1153006176531857422) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 1153040265822011472) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3318163) (lf 1646727) (lf 1646727)) (node (lf 483371) (lf 13825720398) (lf 483371) (lf 483371)) (node (lf 14698537163) (lf 1044959918052671508) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 8560117995003019984918) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 119857371734106) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1144040757645852716) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 140752723427366) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 6789194542823244169252) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1135007170581987382) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 8043708259921224646714) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794255) (lf 1022438076188426328) (lf 1794255) (lf 1794255)) (node (lf 2089087) (lf 8560136028093227171896) (lf 2089087) (lf 2089087))) (node (node (lf 7010483411371519295630) (lf 1026938371845161046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624729795) (lf 9298185951520720978006) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 1153018271159943182) (lf 135805324288167) (lf 135805324288167)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135039056419192944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 1022413881831981068) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 6789140490831622602772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 4228177935) (lf 1144039660281905252) (lf 4228177935) (lf 4228177935)) (node (lf 130305886822541) (lf 1022425977399590938) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1153024869035114522) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 125353251864620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 936849884207251512) (lf 16577667287) (lf 16577667287)) (node (lf 974935) (lf 8560081975002093977638) (lf 974935) (lf 974935))) (node (node (lf 10805797013) (lf 13690830853) (lf 10805797013) (lf 10805797013)) (node (lf 139100906021045) (lf 125358016593996) (lf 139100906021045) (lf 139100906021045)) (node (lf 2105561) (lf 7010555458514021908492) (lf 2105561) (lf 2105561)) (node (lf 3260675) (lf 7969849227131725791292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155205) (lf 3162439) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 927840489888661556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1022413881966198798) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 7231970434992514236436) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16107577512) (lf 1144014369366392876) (lf 16107577512) (lf 16107577512)) (node (lf 14027448523) (lf 1022438072430329888) (lf 14027448523) (lf 14027448523)) (node (lf 141303419314353) (lf 7010591498306157215776) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782210711) (lf 918833288956182580) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 9298194940028278063156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 1022435875286089788) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338862825528) (lf 7674674293757002055728) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12684796045) (lf 1080977169192976462) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 138552290541646) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 1153049057351761932) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 1153030369411907652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204805) (lf 3211609) (lf 204805) (lf 204805)) (node (lf 11879653543) (lf 1026922980225876026) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1022405086275698708) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 6789140491931134230550) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 98966650789940) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 15435874348) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226540187664) (lf 140752723410980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 7674737335355692335136) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 837769595174993974) (lf 5973155865) (lf 5973155865)) (node (lf 101717040857256) (lf 9298140897932261146678) (lf 101717040857256) (lf 101717040857256)) (node (lf 191323345494092) (lf 1022438074846249028) (lf 191323345494092) (lf 191323345494092)) (node (lf 14020088513050675347548) (lf 8117450194722365145136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829775) (lf 15435874311) (lf 10805829775) (lf 10805829775)) (node (lf 4094042145) (lf 139652607492186) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229124) (lf 7674566188674247294990) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1153049062452035672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3539301) (lf 1646725) (lf 1646725)) (node (lf 33538124898341) (lf 1135020366399242318) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 1022407285433204758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 1153029266813255702) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 131951999639664) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 6863008549512073887796) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 855780692867924016) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 1270064576834265106) (lf 918836587491065914) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029082) (lf 119859250413626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089175) (lf 140752723869788) (lf 2089175) (lf 2089175)) (node (lf 1720444884832075838) (lf 7674701319752812838968) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1319071) (lf 1135024762902249558) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1153024868229808142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326247))))) (node (node (node (node (node (lf 155655) (lf 3522861) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 1144034161180262490) (lf 3422855203) (lf 3422855203)) (node (lf 11953940561512800755716) (lf 9298194966416557129828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 3228009) (lf 1646745) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 16107421808) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 1022425977131155478) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 1153040261929697302) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 98964972404780) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 7600896326860307644468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1022435874480783408) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 8560118002699601379364) (lf 958517) (lf 958517))) (node (node (lf 14698143899) (lf 981886982274367546) (lf 14698143899) (lf 14698143899)) (node (lf 4094124085) (lf 139650460008506) (lf 4094124085) (lf 4094124085)) (node (lf 14698537119) (lf 1152999579327774732) (lf 14698537119) (lf 14698537119)) (node (lf 17114783935) (lf 1153029269094957112) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 112160789856300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393167559) (lf 1022425976460066828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 6789194534027151147028) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 401453) (lf 1144046257351671920) (lf 401453) (lf 401453)) (node (lf 8707854107422429315212) (lf 1022407286104293408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 7305649331493499338784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 131950455947308) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 125356405981236) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 140749837197368) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 1153022670817132582) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845205) (lf 1026932871938015239) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 8043744298613848326220) (lf 4228341815) (lf 4228341815)) (node (lf 14832836817) (lf 6936804511016068513804) (lf 14832836817) (lf 14832836817)) (node (lf 3547567) (lf 1153040264479834172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3440975) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 1135006072748081204) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1022424877082640398) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 7674728321559367811092) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 3383707) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 981896874993221676) (lf 1466419) (lf 1466419)) (node (lf 14027448463) (lf 1022418281489170468) (lf 14027448463) (lf 14027448463)) (node (lf 8892402629997261095088) (lf 1153022670414479392) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026205551422750854) (lf 963869285364187188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 112162400469046) (lf 466999) (lf 466999)) (node (lf 12765696388745191374922) (lf 140750105632828) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1040507) (lf 7231970450385677025328) (lf 1040507) (lf 1040507))) (node (node (lf 990879889287708812) (lf 14362402902) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1144019321196298398) (lf 9298185947122674466894) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859747) (lf 5903633721598635327502) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 1153042464039993412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3359067) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 963882481047224396) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1022420479438716948) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 7305703369191469744150) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 113260301967438) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 1135024762163740716) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948559) (lf 1022421580158320678) (lf 16174948559) (lf 16174948559)) (node (lf 2056437) (lf 1153035864554209312) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 963870384741597238) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1022438074980466758) (lf 14832853197) (lf 14832853197)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014032031887) (lf 16912523388) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969377509408) (lf 131956831289446) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 7674593210272011567118) (lf 1892455) (lf 1892455)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1135032459349426276) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 9372081023002843512934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 5903633724897170210836) (lf 7047274569) (lf 7047274569))) (node (node (lf 1006739467) (lf 3391851) (lf 1006739467) (lf 1006739467)) (node (lf 3288686631) (lf 1135024764445753430) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082829) (lf 1044959918186889238) (lf 114912724082829) (lf 114912724082829)) (node (lf 909415) (lf 6789194537325686030362) (lf 909415) (lf 909415))) (node (node (lf 12013723795) (lf 102263641554988) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9297996781644673400884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 140752723509296) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 7674701308757696561188) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1080966174076698682) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 9372026955618059157562) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114456223) (lf 6789122472035066576908) (lf 17114456223) (lf 17114456223)) (node (lf 17249067261) (lf 8117540271112959230008) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 126454441230380) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1044959917515800588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110232232) (lf 1153018271562596372) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 925745) (lf 927840484519739436) (lf 925745) (lf 925745)) (node (lf 44535523106831) (lf 846764697520144416) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363537) (lf 6936768493214165762080) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777044238889312262) (lf 138547525812268) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 882808887701962812) (lf 16577650839) (lf 16577650839)) (node (lf 17114783959) (lf 1153025969352065062) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832607387) (lf 1144026464598868044) (lf 14832607387) (lf 14832607387)) (node (lf 8523341879) (lf 8855464088253328293964) (lf 8523341879) (lf 8523341879)) (node (lf 17248755921) (lf 7010609501709550452748) (lf 17248755921) (lf 17248755921)) (node (lf 3227913) (lf 8560181067388035842110) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3244369) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 963870386419318838) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1022435872199081998) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1153049057888632852) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 13825065004) (lf 3959840803) (lf 3959840803)) (node (lf 8781587041621250719886) (lf 1022425978070679588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 1153024869437767712) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1080962874132037637) (lf 3825410071) (lf 3825410071)) (node (lf 466997) (lf 8855364996966898057270) (lf 466997) (lf 466997)) (node (lf 14832853203) (lf 936853182742134846) (lf 14832853203) (lf 14832853203)) (node (lf 2089211) (lf 1153024870511509552) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853150860) (lf 14630838362) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228358193) (lf 126458199326806) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 7305586271203111387150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 1153040265150922822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1080976071359070284) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022431474555158548) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 7305739397988488773654) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1294471) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1144034160575987756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 1022431475763118118) (lf 16174948557) (lf 16174948557)) (node (lf 2023651) (lf 1153049058693939232) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1035927978779656246) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 8855355991966666555450) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072797) (lf 1022438075651555408) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345000124) (lf 7010609525898806263864) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546511) (lf 17046683655) (lf 10671546511) (lf 10671546511)) (node (lf 13356277955) (lf 139654083887216) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 6936768483318561112078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1135033558995271782) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878649892996) (lf 1022401787203895308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258153) (lf 7674566191972782178324) (lf 7047258153) (lf 7047258153))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 4228259855) (lf 1144034162723766362) (lf 4228259855) (lf 4228259855)) (node (lf 114912724033677) (lf 846761398985261082) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 7674674281662374150170) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 1105964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8043699249423435006004) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 1022420481854636088) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 1153049058962374692) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 1135009369739460666) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107757) (lf 9298086866831360507980) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 7674584201973245181964) (lf 2105565) (lf 2105565)) (node (lf 3162371) (lf 1153042463234687032) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3260741) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 819754098831573044) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 1022405085873045518) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 7969822183543728963604) (lf 1007725) (lf 1007725))) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 1135006070465789996) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551566) (lf 1022425977802244128) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419347153) (lf 8117360113933724549152) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782161559) (lf 819754097288069172) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 8855464075059188760628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 936852083230507068) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 6936804530807277813808) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894349) (lf 981897977524863054) (lf 12684894349) (lf 12684894349)) (node (lf 8523341883) (lf 125358150811726) (lf 8523341883) (lf 8523341883)) (node (lf 1153042465383121056) (lf 1153035863212032012) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3178765) (lf 1153042463637340222) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139271) (lf 3424599) (lf 139271) (lf 139271)) (node (lf 7046832169) (lf 918836589168787514) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 140754333843470) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7674566193072293806102) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 138547525812229) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 14362001452) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 1022435873675477028) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 8117423164328507850784) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 1135006071204577332) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1022425980218163268) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 8560145030894435418160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357582479) (lf 15301927012) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228259873) (lf 125358956118106) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644037) (lf 6493974567954688507918) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 1153042464845299792) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3391845) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 981897979068366926) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 140752723279892) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 1153022669743390742) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 125354929856612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1135039055815114796) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855378520966094717072) (lf 1022418282294476848) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056371) (lf 7231916400593078714404) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 1135007170716205110) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276715) (lf 8412643141396086767674) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089179) (lf 1044959922616074328) (lf 2089179) (lf 2089179)) (node (lf 1720444884832141422) (lf 1153024871048380472) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 1035945571099918422) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7010591488410552565774) (lf 128108608413863) (lf 128108608413863)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1144052852743716988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 1022418279878557708) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 7231862348601457147924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 11142328850567661961254) (lf 1080990365010231398) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8707854109071898132676) (lf 1022435873004388378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 1153025968546758682) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243022086067363844) (lf 126452763508780) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730988573316399126) (lf 8412643138097551884340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384919) (lf 1022431476971077688) (lf 14564384919) (lf 14564384919)) (node (lf 974903) (lf 1153018272770555942) (lf 974903) (lf 974903))) (node (node (lf 10805797005) (lf 13691297868) (lf 10805797005) (lf 10805797005)) (node (lf 16980091067) (lf 126457528238156) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 7231916387398939181068) (lf 1777825) (lf 1777825)) (node (lf 3293443) (lf 1153025970828460092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 12080889908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 1022418280012775438) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7674692292762348781588) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 131953274978448) (lf 12482723884) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858300559) (lf 1044959918857977888) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 7305739403486046912544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6715326495144419672198) (lf 927840488345157684) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 9371981916323250487348) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 990895278759051324) (lf 119311374549144) (lf 119311374549144)) (node (lf 1693418338862694456) (lf 7969822198936891752496) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14832279693) (lf 1080977169327194190) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866527) (lf 139651802185806) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 5903624714399380570126) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 8560226106682844512324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3227993) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 1080966175754420282) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 6936714444521079078934) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 100066162434102) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 16107044908) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 1022413883576811558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 7969885240535582031904) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 927841587722567734) (lf 10268893333) (lf 10268893333)) (node (lf 101717040857240) (lf 9371927874227233570870) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832853197) (lf 1044959921273897028) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (node (lf 3825606689) (lf 126459138850916) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229092) (lf 1153009475066789902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 1153049062720471132) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3359079) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 14362591318) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1022413882503069718) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 7969885235038023893014) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 138549069389948) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 1022421580829409328) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1153018272636338212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064576834265098) (lf 927843786745823290) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227824150619963546) (lf 125356808634426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1761439) (lf 140753059471464) (lf 1761439) (lf 1761439)) (node (lf 14093884496544902529086) (lf 7969849224932702535736) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319065) (lf 1144031962157006934) (lf 1319065) (lf 1319065)) (node (lf 55530505150531) (lf 9298239996915272777818) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 8117423154432903200782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p30792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413e1de910c918b1d7c82788c490932274424512191861e9c1f050898e8a42243af48038432200a88ec2cb05dd4336866911c90f700fc02082d507360c32408c2ef10f62274408511f84e60e2482a48038e1a16e433682a704e20e4c2e8828910f222bc4014883854e220a88ec2c906820c6a88dc6530d914466826881ea22f0f0447f51158432332a889c24719e543e687c806aa22301ac87c80b6a21f01dc03d82baa21b1a643c5510b8d2e17fa784cf991e12172c7c35109a012209a441c271053d211e44188af108d441e16d8334a20b227443d4799808e1e62881c68b0bd51ebe45387af00d5440642981f9104a1faa871c06b21c6086a87fc7090cd216e4185830904260e142e8875f10f222bc45e50fd82c6022a87dc85b0fab22cc3ea4317862e228645d88a10dc51ec63d8806aa1db07e487687d88f9722d43e550f9a1d21eb287bc0fb02551ee60b2813e82fb05f43dc50f589ea022a879c31d119620564578814914722bc45186e290bf229c42f50f18fc61f0e45987c2a1df217c876c8a70fcd43ae42690e9916a1ee2873c16f01e2022a872c0f30115438e3f787ac8f631ec408d88930f9d411e035904710c1438642f88a7109d437e13482ba8fe3229c3f850dd8e9e436e3a983c8a1b33f9c1f050d782e2022a86ac33d066a04340b18140a1a70b8c170907aa1a31d3c396869d0f15428e1cb82a71e9d2236851878a90af22bc42b46458c8a2234463889520ed433e07a808a904720bc41150cd902e221644e8884a1970a9c15048c5918a20643bcc7470ef21b6c1b550c9909e1372863c8b7218b231c4628776a187402445b50558e960e9c82a50c1a0e619722f7c5bb0bdd42fe390868b0eed42f632a86f90aa942ee20f85eaa17318a485bc26906c942d627184cea1670e5c858c2a707c942be235849ea15b1164045507d8ea614141c0850705c20b8c83e50ab82f21f8c3efc8b30fbd42a6823806a8a0b1d4c32d827704f21412853c69320e1144e27d8512a14b17dc31647a98f521ffa851c6f306f522e634287769123224432247a18f4222e2850c4d30d51416e16d905aa13f13bc25250658e92119c3379064a13b1d543ca509b830a4242433c8c710cd1df63a3877ca1331a443be50038ea6400a84bc8b9117620a284ac7250ef5424e0868146a0af1d4c16d9056a1231d4c16d83bb06f90b0613582ba857b0b0404082bca11f1cdc09e833ca11b1a4c23bc7470e4a0ee43bc447388ee11cc018508b8e8e1d74844d059210f1d1c390868b0ef142163c6878aa1071ea44468644a103191445b88c7111921b62e185c704791e963d2886c905b19bc2ac86d38e8e1b4c3ae88b70f52219c462882c8da711a434887470d9e1b4c3bb90070a8d41fe45d8868a0fb11ec23c8030a0f711c42368030a00f401c4345079814e0fe408a8030a0ef0ad435350759016232a839c5c50b8e00c2838c74707621df2837c7230eed41b62b5867f0ee141ae3539069917222ec44b47998f321f0c06050679fca2252832c8c90f4221a446287a9116e15643ae86d30a8d418e34290618e8e1de282fc5c10e1e19ec2ef505d85521aa282dc737027a0cda82cd04f11891dfe3a3877e901722bc441435f86be19122f7c41f0bdd1dfe13883b10efd1e8e322886b113a22423bfc77f119a1e8c40582a7053d415e1dd837aa0ab0b341b547778e8e1dda829c17106c94146433904f918e22da826c89d1015412e06580c9004a01fc0a05049820a049211dc0530475411e44987b0a08b0b7c37f8111066d410e1f7842e861f010412d820904510c1618286ed061d4106029825d047540fe193836282ff1f2c0bec8b50fc9042e0bf800b02f9042608581090dfd40f616a837aa07704fc39b81409dcb0b4c19b451d8b4a168c36445178a2e147437f4edd9dba3b7c21d8ee49dbb10f42238edca07300fc0b4808aa06f17dc229902a8bf3170c2fc865ca06b082411382250e260c22819c209044d132626483f5085940c61bc820d04f53f867f09031086610c426083ef093d40c6226844f093d3f862648fe0a05f003c0008400a057014c815502d80a6097c045502b847e00bc21850298a56149437f502780aa114c04550259dde1a8c77350238f0a386a810c5c30e9e1cb437f501f833a0684186501d836206dc186501b8d7a0d8c043862ea033117435d862e8fdf22d43f7501784b6014c104823ea02b014c12e8240a027003c002800100d610843d5883d916620f2808c74d0cf61c3c3b6500f88ba022a806c6350eca402e45b87a91032227c1b586430dc518d631a863b0dc60dac45188af103940264638818a00f1e8446450058e8e0edc34982750efa3fdc1b745d38b721c3433685d28bbb17042ee500386fa0dfc376864d0ee5400639b86fe9fff1d442378554905b1d1c34884690eee1b642a347a78f4e20b27fec7630c760daa7fdc40b00613fe6385867107321d7a7fbc8c9103722ec40d4ff585960daa2e9c2190ba53fce22c862e9fe31d1c43388690f521e8445b88c90eba18cc3bb4fef8e8e1a4c1388779111f1914464835f9176223a1aec35f010a0d727f6c7030cde1d7a7f5c707069e1cfa7f4c2a70d260ec41f087791fcf209c7f2c8c711893f8e33883970ec5141e2aa86fd070114162aa85050a0e00c27f0c3f5086918a603f80850589189e31380890c51) (ReplayFast.packedGroup 6 0x22da8e3c7af0f8d2f4627d8bd0a38b05940a250c184be09020ccc6070bbd065e0cc819706f243028e1c2a707c147060b68362a37f0b5418451bd82c204fa8ddc7cb0f5546e61ce8772a36f064483e51b5832246ba8d9c38904e60dba8d8c875103946be23785670aa946b616a86fea3571c643818ff0a35323243d0875ca34f19a4384875ca34b028406551a387e6103a863c671072e1d7a7f8cff10a8e18e431f90c70eb946863198776a33f44142e7519d8c0e10642fe519b9f12143c73b5199a0b21d7a8cbc3ef085946563af90c306d9464e34e872d08a2464622f85fca31f1a7439686050bfa0984318518d840216da8c5c56f0ed546267738ee3095e377a8c3c2610475461683f8546a3071004412806aa30319ec387876aa2ff3f84267487f90fe22a2775ceeb1dc6143c72d440d8cfa10342ee517d867e0c1a8bdc09f018545e63d088aaa2ef04348bac163027d45ce382860b0e7945c61cd8380a2df09a41ad516d849a1eba774c09f01953aae75585e91dd145ae3fb8400a2d341443b251678ada16da8b2c567093d458e3cd87c4a2c30e7c1e1515f825a1f543ce515d813e03128adc66f0eb94566381914f8cde156488190510eb944fe07480c8a22319fc2b8876aa20713ec2ac90ff88ce151a87bc26304594356135862aa17711a42a35095821a04fa842c26b0c5d413e07380c8a09709c44454f359e6a17a47e7503587de10c280dc60b0e7540363cb879c9ffb00d48884ff58e8a43fa7f4c74520193f8e3a28ffc9fc3013c8a748c7a26e435231bc041206918d631b863491771d1c7f448b58e4e42ea446c74f11191dfe349877e916701547f048af84d2406a283c7530a0d22b62dd913e914f1d3c82748a58e963fd244fc04921ed22762dd910291371d147f1489380a2412a448c74f210922263a3909486df1d2c1b745cf8b72173a2f5c5bb0bd5087601c821c843f00e410f421b8072086a201c03b0805100601d8400880b00ec20240b3806a02ca05ac035016902be01a80ae816300d405840b7806a02da096c049025904ae024812a82630124098412f809204ba094c0490251047601b811c8183011c0604235809608d208fc037023d101e01d8406823700dc08d4423809a108a212c04d0849108602684208ef71d1c3bd45ed8b7617b2400c8bb100121de45d88768f67231c3d9487f918e21fa009c893002520de44988368fe7224c3f947bd91261ef2443c8931111214644988509083224c4204835914e221a417c8a710691f6645387d88f9b229c3e64807905e201a445c89d112121e644e889a90eb22bc456480f915e203a41dc8af10f12096412883a90e320944454865904a2192429c82510a5211641288448ff721d43fd47f590ea1fd23cdc8b50f3520ce45a88708fef22d4419479791661e5a3dac8b30fed1b8e45286e28f67227c371406b8f6a01aa3d6c7b300d51eae3d6806a8f3b1eac03540138f3a004a3cfc79f00251e6e3cd801290d3232445d88690a9942663a3909886d71d2c1b5436d8e960db21b8c74b06e11d763a2875c8ecb1d143b247638e8a1d8a7f6c7451fd915263a485488a9b1d242a645478e92151a2a5c7490a9517462dc85d08977015425d47b980a21ee2886c74f2219442e2e1910aa077014481d515784b608ea824c03f2091410e02a9042a1270144849506d8e9a41b28aac69120dd40f63a9903c89930154264503384b640ca818c0a5206140de1309036a03309b480c423d80a608f211fc053047d090e029824288630154218443580aa10d2217c055085d10b602a842c88670154219478b8e9e1e2a120c0530481089e020822687071d4c1c145558ea215523b7c74d0edd08462e3821087f717141fd40c7809e031a065c04f019518162e18604828301440a0414380a2050a0a3c051028d051602881448193013c06440c3809e030a062c04f018902f601e80bc824b00fc092413f80a204fa2efc5c10bbd178e2e085e28c07170c30146018b8618022ffc5c30bfd17f62e185fc844b0104112422d808208b2114c041045108ae020822a8823010c208440f8086103a20ac0430829104e0218412882f010c20b437b8ea60dea1bec75306f90dfe3a9837e87031d4c1c04ff98e8a3fe22f0c5c10bc117962e085e48ee71d343b947718e9a1dc23b6c74d0ed91dae3a6876aa27b013c89e51398e8a44e2768c0411da142f63a890bc90db014c4364d99850609fc6cc47978f2e004a8a9c0dd01c23b028a8c4ab09b9453e06180a10146197257bc2af054e2bda8a6c4310b8a0fdc37f514b8dfe045c05451498cae09e413b86ff0a03140428180308153195c32a80a920e5451e19a81f1067145167678f7707be3d3a8a1c3f908fa00942845141839e072404c80bca27f1a2c2f6513d81d212fc89e44bb89760fd4217513d8146031289dc66d04320a22847c2db0776423a89cc7490e8e300a70bce01052a3cba70ac17106b536fe70b8dbf095e3852768c073004208a26edced11bb612bc769513780a2014c19e51338b761a3c3949132a26b1c2413a88c5876e2312899c2330bd9231634988198e8a23123d4c7a9103144c638486690ebf1d143af4805913a2012897cf0d1c860bac7bb512d9fce0f8a895c7df02f144a613a90548ec31d143b04ff584ea3fd2893c22f054a0a7a892c6970d89448e15382191dfd)) (q (ReplayFast.packedGroup 6 0x1424999832f065238041ea8dfaa66701347028c552472315c0258deb0bf64b142988579028d14c629485310dfd48e60258deb26660cb41079335247237ea99ac3df208237d2999c25d04be37d41ef8dfaa06b1f943e5811ca057012c6f5804d1c0a315c62a90351c0640ac80b90371bca178c70685cb13a940ae815832f06620cb419490450dfe05041fb927d8b0610d2815c087010a10c481583f7066249f2998c25f047d41260af9048a65f09741358602a65b0b8413b837aa30f18148c385fca657179413385dca5a31c14968532981da03d4251532781ca45ea8e5c6b90d621972444c3af11120d1c8e588caa64b09b40b68364a6471c9483050c5a18a22a28f9c677073a47ca990c54d0f4a233c8aa5169a20615648b446cda3321dda365c6cd0c8e1b2a98fc67909de1b0a45ac5bb11694c760b08140a6371bf42a785510a0a0e0a828d0510a954c66863906920ed4c5e8bc873aa62b1cc48ff5313805608ea988ceb31da60f4c760530f82c60512986c8bf10f21a92985c7a10ebd41f62a8907ca613184c39d530787fa173a8ffc75323fd4b4e336834f04324b4a982d19f0ba14c0e304868320ed4c0613182baa5ff1cec43f85eaa5fb4184320836aa5f71cf497cc87511314bde15a8288a23b0d3c88e52f585b60dea83bc66720ed4bce3489260a5e3187434b86c2a5df121414552eda4524182975c26704594ba622c84168f670b243d952e78f264442972c68507564982971c3ab04e64972970c41f22aa233442484b2a5bf0d1c1d3911f221344241f052dd8e9e1cc496dc2d30dfd4b6615a83e0a5af09cc1b552c98d0a1c6430992c920c142be27090aea2fb2334465910510ea174439e821322f94b3696688cc90ef21dc44b5227a44e232a96ac61325a717448cf873ca5a3184c2e7519f90ee22aa458d19f11614b3e16c812106114b3643c86a6a597419c3bb52c9a0ce1a92963c1410782050a943d287081d4b16088810f0dfd4b0e07292c183ae030a956d2ad0f394afe0b2852102814af607d811ca577191c32884a2895312a432584a0a573037c88084d8a56f0b8413b8380a56b10e41f6811b25261002959c0df25631f9c0fc52af82c6097c1948360a55b1f5409452ab806a036c3ce44958baa125420852a98c9a196c25252a785fa0492952c6750c594a8e2d485a70d914a8638985e4a53f21143ee529d87da100294dc3b107520eb45a25299880220943e04fdd811248b279acf351fb94a5e2298432a52b191c32884a4a52720943e95291904e0f8a3ccc0930f3141ae331906aa51f10fc3d7528d81120b0a945c6630e160e543af433b8e221dca199c33b0de60cca944c023011548fe071923ea50f1384216411382261bfa942c0fb0235082e1058228a507176411452818bb618c293fc32b06421bfa93ec32d0dfd49ee3fa87bea4f3482c08d52778bb6104a249c493081d49d607e811aa4e71304296842ca4e31f5c3e5811a8017002c058526f81f6046c3e487d5113d49b610f926b846a1ed43f647d18fea1f42934c315040a08d23e2c08f01821f1487480b0a4cf025c07180c48ef33f948048778a4cb20a4413881b1fca1de2931c6fb0dde0ce2930c74b24be222c40f88cd0ef1497e36b86df24bb418492dcff706d541ae835875ca4b30c24186925784ca089a92ac2c906820bba929c205043e08d42e485e70c5942b602190aca4a3176c20b523f812e02f2913c8750e79436e3199060864f1b6c1b540a1a47e19e4271869b01421b1c19381f321b90c9e271869b08d6133c271869b0cf202843638269244e0c9c2148362864f0c9c191910a885301fc15d40a188d619e4271869b0142133c91384e308d61a6c05084cf08a610a430e90daa49f03fc094524d81a60344759524b82d20bec1b2524981260302920c0df01aa375a70fc037007600e470f50db89c611ac33c841321b502860f98785247e138c33c846b0d36028291fc46b0cf2138c2e185c1247e138c33c869b24821b1a923c69304ea2062922c4471ae1490692085c3244d490e0b4830ca48309a42359223099d48fe136862d08b2436e2cb849e8143436c0f9865d0142030c07185970949437607390dd1fc148f61928144a47713ec5ee523982c60d8a91bc07f018548d63838b2ea4671c848439075113948c62b6849ea45f09d4150522d810e0d8a81ac44d206948ae390908722e648a643a88caa44f165c2bd88b2a44b081410d522381ce0aea910c39707160e545554fb59f6a3e4c1e98f66a43f19c43b1521d82c2051290dc11d0f961f5a90cc80f05e1485e388839d05aa1db490ac64d0701484e16d8336a423094c854520f8e061d82906c37d06fe1bcc329878aa4171ef43e7520985960e1c1b6520781b6137c87580b2a40b19bc3b15203821a0502900c731077a1e2a8ffc2db0dfd47f638c91e4a3f71a7c399842b0bf947e622f8630a3ef086438685d0a3eb1a4c3be51f38e221db28f8c2dd0479476e1de82db0e62476c3c551d38cde474a8f7c3cb23d547b61cd903ca3d70e6c8e851e9868e1cfa8f3c4730cb947963ae90590ef5478e8a48380a3c31ccc37f51df8cfa477638985dca3b7194c1c181af06f5476604b8030a2d319bc8b451d782be04fa8eac233053d474e3388acaa3a30b541be504b8d2a412a8e7c27906fd473630385fea39721d439f51c98f66) (ReplayFast.packedGroup 6 0x113c21754618d120a82a2fc3bb23d5063e33d818ea8bb40f4388945b8c9a1dcaa2cc8d10ef9128625084a50cfa40daa2bc0e522b9515638186cca4e303ec938545382964a12a28c52d0281513e0b18325027d51368749400a89719d42ef54498b962f32a23c4970179044e08a8112a88b122ca21c08f019e02c2a20c67d0bbd50fe01d8441215150f62559248a8771144045543981be509a9eec09327b950de0be80b0a86b07bc99f5433889e13142165431899a0774933542f908a01aaa16c455092e103aa15c47f016150a60249427a15250963f481f8a84711fc2075421804a02f2a0fc51f0a7d5076285853ea837167436454198e6a18b21a2c3452771505e2ed862ca05740ac29d54158bee08fa81ad03503f1504e0b893eea8231164209540f88ae14faa06c1712817117c29f5409803e005c22a90e4a80f0fbc226840ea80b036c24480b0a807036c24580b0a803024405853f582a64fd29ffc14d21da04aa9c2c26d011549c60a5927127094ff60e89202a7f7023c06780c0a7f305c41b153f788a210b29fac0fb274d4fce2438400a7e3099c8134905a1d21fdc9f64903920a240c04553ef84da0d929f6c48d0802003c058528f809a4a3a9f5c017003e022a17fc015003a022a179c2ff05e61bfa9e9c1e527a54fa624680b0a7cf01341f69182a7cb09b43164301824a0bd418086fea7c71a7c2ff409d82a649d204dc09b013a19729e9c51f27a54f862ed8410a7bf037c06a8dd8a4ef116493b53dd895e03029edc32f20814f660408089017a00a420747b1806e1ec29ebc03702ae111c3d853d583ce45ea9e9c165240520fe3fb883ea7a30e1c1d488a4a79f0f0411d53cd8e061d7a3bcc3ab04e61de29e5c725075e0d0486c9060a7930fcc20a53c781fa4ad29e2c1e5240549ee287812a891f03bc247809d017902d605a927b24494f0e07e82eb02390a3614080b2850f0a1c31d828ca503116494050ef83f243bc29d53c18bb20c3a9dfc1650a3e05029dec04b087e17a43d687fb04694eee0178228a42300e40a88049089648429dcc14d01fe43b409453b781fa48e60ab923902350446293811102814ed608687b8a767133421653b1848e081410f53af899a45729d6c14b24dd4eae03f80830a7d4ea633c84a6a74f07e40bf811aa74b11342669196a01f03d48074daf8076110c854449388aa124a6d3cda707b60f546d74da79b4e0f446d453a3a7360f5469653a18a1e323a9cfc3d707a233ea9ced39d19f60f7c68b539d87b60f7467b539b87b60f4468c5399813e41ca9b4c05100a6498a631d369198e345c1768c62a72f034462653958d4632e29c9cc5d02ae32ea9c8c56f0ee54e3e3068bdea71b122406d80b6a71717042e189d70c16277a9c4c2e902aa04729c3c14b270b03ec09453838dde1bec19e9137027202a29c0c5c30c264dfe3058be6a6fb17042e18b350c1a2cda9b2d3651abe11046b85113a6ce444c66d537b85da48929bcc6bd0c4d4dde0ad815318e14dd6194823ea6e7038c04b80c2a6e3035c9b7c091015d4db607080d318994dae1768b26a6d34da463382e718bd4da617482eb1995490e1ae924306c54d9e129824d19854d9622484451ab1438e10290e2a6c7035c06f8c28a6c30bf49574c3b8096011c61d535f812e031a9aed35d1a160924679535d84ae093466f535b98d6143c62c43719116207c1b85359810201fc1b25357810e02241b252c98cc24b229aacb9f0c162e729a9c12b21f743ec29d5351819e42a29a7c0d7012202bc0bec17d03f14d362e085c304da18b40438364a55f17042e392ae901b4024406534b8b9632d29a4c14d0255321e0268049190d2f3e2e085c3179e182c5e653478dde1be42e185c50a66130421753459afe35e439c8d28a687117c31653418b82171c1338228a67f131c933533d8b821714209533b867e0f82866c729075a44cc11990cca6730c5463d4c57807e315a99bccdb18ea0bac692436d9192206c1b653359a4a0f7c6855333997a348c1ef8d08a55f099411450a5998234a41ef8d0ea08f097411e4c57820e0264839418f8e1e1dca0c5c18f031600c24a1c6850ef9083e024820f1ba514c6823853a841f012c6f5804d1c0a083c29883291bf6250c62b8e09214a114c95750a58e26012c6f5804d1c0a42949574943809a38144a18c571c11250e8248dc5009637ac29883291bf6083c0258deb12860bac6f2830f0bb24abe39c8e0ca4731f4c432853aa14b0984852503787de104a298c04d1c0a14b4298502b906e2182298c04b1bd6013470290371c1a40ac7048531010e022439c83631bf514c68158e09009a38140258deb206e383491c814302c614c291cc20f005a48e438984131c06275439c85cb1bf60bfc6f25239809637ac9578530a05701347028e0182ca17ea107c04d1c0a083c62bc1650a4217ee228853e841f40ac6ef81611c12012c6f5804d1c0a315c62a9239041e17dc2fd8e0d258a04fc0ec8e0126664704298c7391bf5083e0258deb009a381462b8c55041e00b4015810f047e14c40448430841f05840258deb009a381462b8c55028604fc29881d9041e380411f933384ba097c6fa83d31bf548e68158ddf02c2012c6f5804d1c0a315c62a832f06620cb419490450a62076c0a0502b809637ac0268e0518ae315491c8531205617ec96286ff07ee))) (q (q (ReplayFast.packedGroup 6 0x201e3098806a8df19fca37487d810e021431848078cce174443e883b100e2264144954d8c821a9aaa5c8050515204633382190c264b542e886db102121de43b86a4aa9348fc0e352f98d06183497c51cda09a21e414f86a7045e4732aa3c22f067e0cd2884c3a904ea0abc884836aaa8b1a7439685feaa87041c092554188ae103aa9fc4a9089a1282a80d501033554f605d80b90185120624086a8aa774a84a9d85de89d713ac209553b88b2103aa9cc4e12a6f11ac2525535805a066aa99c113033528ce5308389146554c607682ba88530214214552f81da02f2a96c673111554ae086944ea1431a1c8505529810201fc1b14ffb8c1a1a9a24ec7131ff51246248849d0cb94b5633092d4aa4f3dbc79c83dd1d795496328849e87e30fc420a552384d20d8aa2dd45b0701548634486a69ff719f42ee8ffb0bbd547e1118030a6574caca83840eaa3b0f2c1be551b8c0e084c2ef4af9854e0abc57c551982d60492a8bc25f0479464629f85fb23214c0e3308609260621dc8fb551589a212a28bfc6530cae196c8bf551382ca050279fc26b05893ad679f83d307aa3ad2a88c6131005543e3068c089e7f3cfc1eb8ec2aa1b0d3c1a38b0287f30fe4284550b873e15bc0c755098c5e177aa83d32b0112116411285deaa0b06141bf4a53875a294aa81c66705154be683b92f92969540601485089fe7177c7f985e4a9ff0614a7d54fd875a2da27fdc2231ff54cae2f2932b044953ee16d83bb07054c8e1d79322a30b41bc27d91851191527e2b5949ea5a3184c3309105100a21e4968828b09121aaaa7cc26d08a618c240bc31b053e413440b51278d2e1b1c893910aa9ef058c0a054f58c0e1a9aa79c2af223953c60828140a9df1c24a7692f921b553b63099454832f11bc33c8196a9d719a438485d0a1b7184ca5a48278e321c0c41488270f423f9486d875ea8ab1a24a2a54b58e3e52d2a74c04100f600fc03c83630609539e9218306a97f00bc1fb94bea9cb1984309910510f24b4424386a4a9c704840e454e1a23a1c641ec94df8c2653769138942a59b19dc44886e50ed90dc63a58370a23b1a1433089430c264b32406c38704324b5c406911ca9b719dc56f54d987260a9c138913aa9af480432992f4a9ab0e2c13a913121864152899c60b2265534e1c5875f116e40241d5872520aa19048cc54b1916e1904a5854d188a610b28dbc563236d533e16d8380a99b19ac3368ac4a5f74bec35354cb873209c41548ff92276532640388c2a333466483050f589e643d296bc2cb071a4b5a9c7c613271d52de1a1871f0e79494e1239252a3c71d4c8f141978ea6065a447c747111d46a633191a8a967198ca5b528980864a22815c443205543be0ad90eea7cf10e49f340b5848e02d29dec24d27790c060b4830091131c6444453a782a64e9a943c44f250d4b4e38692d2a2931d4c8a4514d80aa4532a42c387296551a62259484a8cb198ca3454558cc651923bcc3890ef14ffe07f93fea5c31c64a2a490581ae241292fc14d03f141f634892e08a9f153c83e463d8c7a497a31bc25b0c6d52fe34e94bea6471a14991548382aa520aa3fc45528fd439602890e4a78705549e153dd81aa4f72146c0d9051949ee0a8927aa6f7091c9bd53a3867e4e8aa63c15302351f1606787c4a53b10f494e54c582a24af28b9c71b22e5529e0b294a6a82f099ca0b5499898e5262a47c453291d52261339488892b117424a44c388a6130a842c45d210951be1d0946ea8bb0e74a2e528384ce4a0a940c267250138561368e14a7c311649f0541584c25052912c24724494b4633092d0a75f07a49d752a782d24a9a45ac68d11694bc633a92f0a4e7113c93954c384c6089a926c0d5249949060709240a47b058c91e51d38cc6474a456c7211159227e0a5889e913b1c8444e48918d322242453c731114d083e023820ea06f113481b535f81c64d7aa60c4572679465e22691968977113c25d51578412455a821c44d208540ce0209032a97f1cb48c3488f8b76223c84354bd870e0abca5954bb872a0abc890928aa5eb0ef497a51a9a3524c8aa3cc2d928f152e683d90d303120e02a5bd199264552d61a3873ca23b1c1c88e54b3875244249e854b1a0120daa206c623081952bea0385fca95b18cc31d925ca9571cd430250d784d2435a208c411005202f2a54c2630449529e2918142a94b103ca208412a947111c070879ca943116c29f549f8cfe1dcaa4ec44f098210caa0bc459282d526e0f0917aa93307bc89f54978112021c11d802b0285525602481510f5d477611291dd044d524e044808305755246102821ca91f17dc217548d81d2131ca45c1e922b9494622c9250a913176c114528989de13d4944840ea90f03f40ab811aa90b09640ae87ae801300ec41787af00121002001c0e722f50006000800302f5520e175811ea903463c313547f808603bc24b808b00461042a3ec0e9018d511e0779446a01f09ac80740a7814e029432e45f381ea09ac35f82be898717cc261842ea10b1afc842547b892e501aa3cc2d7006151de017822689270fbc24954758d3611ac33c865ca1cb0584872502ba0561002a39c72f221946b63a991aca8e30e541a7913122f245ca96fc38925bd51be2b8833aa8db06340c49072a8d7039c7f05469856a431ca33d0690d51519615786a6a8c7) (ReplayFast.packedGroup 6 0x127a283c5070ad256f2460c7a5118142ee27d90baac67084c303905ea1f343e49b856298cf258a2b05c0fb0f614b7e08192df15c555de3c986c4a0ab0e2c82a511faaee447aaf8c467111547a638191e91156415640d87a120aa18ec3af440988da1022adbc5c12be153ce1d894f2ab5f19d4adb47518e46582a27fc75109fd536e33c95aea26f195c89b51f78cda47da966c78d2599141e2b4839f03220e0437694db0a0d58c602592aca2fb1c148be431b8c160c6c8b9562f8cda182c8fb919fa33e45caad5c72d2b5558b627784a509524a542369411263d58ae27784290d9558a627786c8ac4f134425254d3810e534ab12c60d0c162cdab0fc3a12c3d588e3c796218ade4602b0fc56f296d587633d953aac1f18742f054db8c961dcaa69c07f09ed46563319194a3c3206c86dc27506d5428633290a0902b19dc3c986e38ade1dc21dac44b0a610c6e8cf961482071c7c8f088c91036447ca69960f0ade063c081870515b5040e08194d32c1e15bc3b9818f1196232440d911f10ea2b6c86d94da8207232c40a83b5059a1c7c1a3831b063a232440d911f29a60c7c46887a710ea203c3808711296a47a4558844b049a054408142f18cee1e4c3b84103870e48241f083e30dc60bc408180dd0f610bbe1c382eea9a758741c594d2ac3b232440d911f15c1586e34d84ceab6f1a5cadb53078d8e127c3039306a3cf1a6c8f3535382a24d4a18fc04b00920c7ab0cc74b0d2609d444554b78e221dba26bc707296d135626a84d70a614c263829308ac2f21d432155258cf213bc22f84572a4a4c7a40ec81d2c15562e34b958aac2b1c1433585d090430d1c18e463f9046234441087a509f6418431f854ca9a71c7ca695613a3760472a69c70329a5584630688b4ac1f0e1438f82cd24b9582e3489060a9a70b341da94d294f7041ca8c45df8d2e18022eec69114f504ee33e87130bba102c2ef8223093a1404a3c8121030204ec08b4471817211c4252507b8cfa41ecb058030ac1b057c0a1560b8816127a2b2c67f0aca1dc2a8fc6750e26547ab04d4ad233113fe2e184feac07007cb01552d8b7254b2af5c6972bd508a609280850451581e375864b0aa952ce34294b2ac0b198c3ae560380e20492b00c269207110262768409093d47262dc91c9234d57fe028804f03e9562e33a861d2b15486690c88bca3c30ee43bd44ff89fe4782448c6e51121562eac58600a33b1194352919d096557f60b18142abd719d4af555fb8d0a46a2afcc2752bd154161cf9504aa5b1194a96424184c20902afbc60d0bd557d638c88b8a00f401c83755f38d0a41baaf8c5c30c4e35faaf7c78d114d49761db869304ea497219dc3a1067557b638883a10ed957ae30e86c4abd31a542329082aaeb11a4aba55e78d264b82af2c6750bb9578e20583faa5fb3f9480492fc918b0e441398671118957861db877aaa134cb411e5507844a541ca8442df81ca031216ec2dd05bd577e3bc87feabbb19dc3c6876aabb70d3c38c88a2ab6719ccad955d99d6a3dfaa8fd53b2a3d575e40d958306bd475613882a723a9575632d8554aba7010401f830cab671a442329260a9e3425cad952df854e4b7a8c3c15f29e110ae21587330d3e461aae8c3b10ef5223e345888e918323048ad54af8d2e1874a5785dcab9f0b4416787970fda086aae6c2692381572e34d84e30d8d1b8e3a386e2a9a752b4a6955c9873e426a82ec66720b9571e39a910a91470e4c45d481da00e42ea321c81d0c851b8e31e86e31146208c321c8cb25f918f6321863cab8b19c41cb9198a8bf0614a2f55c388b24cf2059c08f019e02caae0c181022d56fe12e82baa51b020c94654d78736535aadec1910a090f061e095bb8e621e2aadcc73107824432adbc61d0d8d56d633c84e32a6d56561cb83472b2956ce1cb9594ab6354a486f55af89c611ac25155ad88aa105a094c0fb029604a2a42c2a729091ece38f87b2ab571a742fe5521855e5482ad4c457082d569e15786890d5154ee02180410bc9547ea8f953aab4b0efcac651e98e3e47a2ad1c3972a9556860378030ab3f107c288559d89de19e4acdc55f2b3311bc252554b8ce2431c15382712a9622faacbc735066956561d691c2a26f1bbc16d83bb29f6065489b819320e5564e39b9148ab231f34427558f82c642daac6c18523d5562ea0385dcab130f8c1f080dd2017095ca1344eb894a13ac253463587161d141d382cd0e5618d4805875eab0f4024ac1558582b64d3aac1c6430dbe0daa7a0ceb71e8156061d68b5eaaff43ac058517185aa45c2abec6eb0aa955ee578860915e91e663cc884aaaf31344a325577a186431aabac6951115471e9248159238d55ce02980550c093fee3418ffaaae30a9c518556f854e2ad2ab6c2a715d555ae0b585fa9d6f3adc7aa50eba1d61362ab4c20904794b66863909725b143c606090f103f1559e0a692b8a86f024406b94369daf0f4c1ef8ed68253486c094556581fa047281ac0fd02a640d20bfc17f03f1558e427882f08055586306871b0e79557e33e85e0a5b30e5c96c51c78892471a3cfc7fb0f3d55762b787949d6f0f5475b436f875209d41b7555b8e261032aacc13302e5555e3369105100a554c14583fd015612a2aaac735224d554e33685ceaaa316ec346888a85bf0b7c01854bd869e52f2aa7c7350c05)) (q (ReplayFast.packedGroup 6 0x161453a46ab815a1614b26466b8dc215322a5c71d083e1a3497f4207840e1c0492380ad0e220ef4389854b218e19ac3554711815a2dcc3884713815a19acad28a868e2302b4a6b839b0cd6081c92382bd21461aae56f94ef157519ae05695a50f22229c52680ad2b4a1c04103834726fe28aa2a5c61328a90ffe86390972165081e38880ad2b4a2a22056c66b15c6491c335871117e219a4389870107fe2e1c1c89131117e44142e783fd04e2081c5f780ad174a1d142dc86eb0a962efcaba8bdd0ace3ffc0c38a8a8a97536c055954a87ff1c0433587130e222fc4138820717de02b45d292470dd646d45ee86690e8a16e486383972a9622fc05591052aea173cb2f8bbe840f09c43808711248e19ac38982b5040e02b45d28bf1072e19a489888bf220a201443c85cf2a061a9c35583fd01561a1c26884a308d62efa103c66b015a2e9433c8bef056a19ac3888bf1015a2e9433c8bef248e081c5c38391226222fc43c82730cd21c4c38086ab09a215b4aab42078cd619348b88185151505de1a392d8815b02b445587a1209502b6923866b0e222fc4334874513de27ac38982e50e0248c45ea871d2bf21cec39e8537209622fc45b910510ce58542e791e507fe2a2c2bc8bdd2476119c2ac91c90a96081c08094b516b2517c5c3838b02ee1e6cae787ab015a552a918d2470cd61c445f88745209622fc2bd8bbf08ca48c4571504b8cd61c445f88701209557e638e85390e7548c62dc966ea34f1d2cafc4b8f91325482389d2472cce2e3c389866b2c3215048d3923b235f2f542bf8a8aa34f15648d38467116e219c2a351658c162faa5c7c7132c32491cb3386690cd616e43758bdd0e8a59b42ba8b87177e0e2c9e695f9116d2a9e32d849e8e27491c309866b0e262fba551cf5f0b963bfa389caa7154619ac303869717ba1c4c37285fd206e13bc33c9667248e19a43a285b90e02412c45f923108d62e3c5df504ba18e2b8a5c7c46920962b8a553d2470c1619ac5f54aa3a48e182c3358aa70af22a8a553c6eb235e05d433592470c261b943038aa70bfa1a5cb3386690dd646d4b2e8b8e954f491c309866b0dd645948d78187154d4596389903708de19e42779164accf1c443358bf0a8af039cadf41d383a6515ab0cc66b29c32e94997c58514c94c1e5a3834726fe2b125bac60b11392d365a6810316e94bfe30592fea2671c64b1e510b905a29d2335c719248e1c0488586692cce1c64ae8910b072e0e1492396690cd65384af08669119a232488288850f42469c2ab84ef0cf2491c38987010dda1b940fe8abf030a517c1c081cb1576194c32d80bb2266127c9838add206e4cbc15d54e1a48e442c38086930e321ddc46487a10cd24b848638adf0c2653841e69226a3cb185c12894eaa28f0e2c5ba510b8e3257448f28719248e1c4437291470c0e182c8855147919621d4b3487190e221c0437686e5296a1cf45ab833f228e1c4438c9676a3cb491c38894f317d919ae335967123ca59a4388945f16ad19aeb3a96710e32491c2dc871117462e145ed866b08ce0eac3bd9619119959c6b34857923ca1c64b3c96712ce62d1ab38d67128be59a2b3cd67123ca59a4a2f8b50ace3491caf08b7d2ce22daaaf0c7192bc159c638c9672a3cb1c643ba92470e020c4408196790cd259d4b388b6b16fa4a6c2ac91e4ace359d4b3c92470cd259a438c8701075e0d1c8f2877b29be155c4658185073645c40fe88750396193432982792ce252d405e952f0c0e13d436356798e32491c38887010dca0ebc1a391f529be232c5f68875296a45cc303910b97d2442cb3bc22f0efe2b82b3ac5792cd15396a729184ace31c64b388ba117b259ce83295d0ace31c445f6566f8cda412ab36c5632bab0644aea9170acd70eac46591f4abc30e2c89888b71fca5782b34c7112cd22a22b1ed63d116d59a692386690e321c0451583972ccf1a4c3665665871644c2193c3ab064d416682c877c8c8309c41af43278efa1dec3208326acc709d4aba516789de459ab30c62d0d95597e1fe94daa4a71fec3fa9252a43703ec0a5921aacb708bc9f15659a51a03d427b54f19fca42329bfd4f1218d491e389924716fe4dfc5f295a515054dfe1d8871326fe1c0438c86932b8a2b6a923d6590e264dfc380965b17ca0edc1c59246acb71c4cb2d565d87160dbc86193ccacb7161454156598e264dfcaa3c67115b517b645e8875117e221438d87010dda1b942f695470e79595e1c59004acab114c1338630aca70e2c3b05651868e209c1f14ac98cf22b22b27c6910eed59162349644a6ff1c443898be2a44f1c6491395f496e716145b94bbba6fe2f825b9c791150e1c4c54186130b021e4438987112c9e2ef45dd8bb714ea1604ad2965116e5515645f887928a9593e2c2964eaca30e2ca2a90692261593e3c885772c9a1c4c54086950e8a11a45438a8329da198c2dc889706be09bc13a91ed14b159363888a88ac970abc8505533814e54cab24c0f105894e1622e9384ac8f0d3c383873cac8b1a448c25643856a4282b20c7232ba158fe39f88a92c7b3f94ae850e3848e438aa8dc4570086013c07390d6a77b08149de48b1a2e6182c45852558e0e203c43a92552a36135ab1dc3d71f09584e0ab80fd2c2558e607682c4ac6f19e427786c6ac6b17a47c455bd87263dda2b4c46b09c6) (ReplayFast.packedGroup 6 0x14761ff91650a3a020c2e085c326b24f946178c1f0cae1d9c8b84c1f810217042e3822719b60a141cd8d448a3b14741ff9165213e437c15385c10b86171c6858c1d04da59c48f4862d08a6116422f803501ae337c662843708ba340c6808d070096091c68283ed02b61eac244916a95e3467ca754933a2f245ca401cc1919560a04653451da13e0ffc32b86fb12660e040c4818d15e2147486f8c1919620a0c655451d8312063457883ff20b61bec374930310065a3428e901e95e3171c2e280772b4124ce1ff905b0cae1bec1cd8af103420e0c192880300ee01bc4994af187fe0e6c8b2934d197d24ce37786f90df61bd437481b322960394401d0df264a5a323b3c933126251b228ec5c10b860104a36807527c90ffe1ff851d266a4e749b4916520b61bec2e086e90d760c2c3b380ab10062ae42e09165266a0ffc28e939d0df61ba482d93690d760c2c3b380ab100617042e18af115ea2bec606c71b28e1200e1c28c1f226e200c60651378e16552a60fcb3916821c24aa54767a66a1bec374905b22ca4da41ff851d0d760c2c9ce83a3213e307c3b38cab198a31841ea82eb09ca0eec524509f926244dc51a46bba73a1954324803f038206f485e93330d762bec5778559213e2b3235dd333214a19543248c1f0ece342c60e86bb094a34142458ba48ecf0f7c3b38ca68a3b0ffc8b2905b0a3a488c65f86bd1981488eb4883db1a4a1af4694451da4c64cd49b486ef0df61ba428e83a321460c2c0d38121037a02a4a2b967f066914768879263266a4da48b286570b82170c1cd851d29f65a5c15d9223010603b405481050c5a5a52b4bc26b20925a5699b8a488a3b4da437786fb06ea51b419a80772b7d0ffe2e185c70a3a411c1ff569383660c2ab48cd450d7a3522abdc5c115f655ec5a043ff8a3a498c078933526d2459437786fb066a076415d83a503ee195c37d85c100f609ac1e4946d070245c40d9933715722ce45a0870907fd147682d864f0c921472b47c2610479307e67b8cc70502307ab3ec25104aa3312abdcb912af659f299ad16520b617042e3966d23d24cd465f968d8c9e192436285b50d8d5a2e2e185c50a4210c2b44c5c30b8e411ab43d46d07055a1622a933ca2cb17045f285c322c95a0e8909130ad0351b41c052638b86171c8239262acff07b41e4534ba696329ab3ec38d199555ee606821915f542f62e385c521794efe0f793beaa1f1924374918aa0b717045f28bef2a1e416c19f85c30cc21c14abd8beb0d061c6c97d567b8c921ba40db81b90ee559e65f7950f1afd59de0dc849ea0b717042e1862720b559d666e8d0f050230c2b39ccdd1a520bac63b567184c221b2b37c5c10b86020c040862aacd31a0c98c557b856a2b8a82dcbef2af659a42b7864917de55ecb3486e90ee617042e183a120b542f60c590bcaa1f184c2e085c32a1d59a62e085c30f2a35fc66e96691ac2172ca875669a67a115404180891ae60b14b33c6a31a1d55ee2e085c7045617042e394c30b82171c11386fb2af659a4377825b066a0ce4b33939da73a32c465683d91955599e0ec83c8aaf72fbc2e085c32cce59b46bf8d0f056a55eab36c5c10b8e530a9caccbf272a32aab34c39b0cae1bec3748381237e59a40ce8d491a520f6c66056698c921ba49c88794accf0e843ca56658caa170432485c508aa597e2528414a1f332d46128c9b01ae054c87c5399821a4e62272cd1919fe0f7c65944278c9e195404384e50282109c267565588ba4b62b26c64d0ca61b12b0cc279032a53ea981c0f121bd486633186d2a11f19c49e6505b965e2fac5718bef26062f92800c079211e0eec82d825f28be0d923b2d2190ec90b7616e9000a35713ec8d550b58d360154027846b2169406e38d901aa0e31a4483856098d3a1cb4ab955f980e201d429f44bd8d36192c25e86c28c8319c432053f180824fc236bc2710ce20ec434987470ab2119c44d88bf116e222c7f286d70ef5432e13890caab9f0a9c9e549bd937e26f40185163a2c60302878c08f21e1561e1ee83d71f3d555e18a8234a3af04148eb543b80aa50eaa78c0ed01ea4aa2a77c163278953661d592d68f534f443d494d8a9af11ac27084ce87671a3c1d954bb872209cc1db88198d26206231fc7230c7d52c62ac915a901f421c83a88ac8c87203c32154ad889e10c2393c607116917be39385eea5ff08e4a555081874252da7fbd2d71fd33fdc3a846458cce19123a5c74b0ebe22fc45b95872cc51b7e2dc8669210244c236ec6dd0da21b5c36f8fe8a5b3170c2e0862ca4b753c445b524784e60e441d588199032491c36a925aa48f41843678818a253198c3af51198ab21d92437c7a5119e21bc411832687670ecc894823322320a7a91dc26d06c148c605691570476097c18351e984ce089a170c2e104ee0e0a8f2c25f24854726056830d061209948e04767850230622f7c68d0bdd06663b381990d4d3fc627d87231fe115262348548a36b0eb4a5d50e3813200c2861c27307120daa859d4ad2c1252c43af50a3815a010401f830aa12f06148b8504ba0661814b2a85fe9fff430c86d4b738096438a389c79122191c461c591e88d57182c45a420791561e84b3240ad840e02b42c285771501081e1039247015a1aac38887130b0a2962389c6690e8a16e41c593cd2cc622fa388c0ad0b02)))) (q (q (q (ReplayFast.packedGroup 6 0x17a40f780c9099a355a5a2cb69064a35340b1804b04da0a74623829303de030c6808015012e0bfc6128437168a1eaa5b4cb69181f091c1248c09999a59b46804b69819a020c02585c10b861eac59fcb3f27ca357a5b2c3110fae2d925b3c32906222d969c38c8496c3012c12687aa9697012c0248ce9065232125a2c0db019e3564623804f201d18ae2e085c3086e2cfc3158d5e967f10dc82d843f16235a2c6ab4abd957a357c39c8b039ab616cc6b04abd8b82170c9bc8d6094ab32d450cc5b51ac125e632a86492cee48fa315c26b0d7a18aa3b6c15302391aee14292248307060c83945cf8c921ba49c8451d81a2037461e42b3a7364e8c68b41d585660eb40ea43ff8d4e41a489442b387fe25e44bd81d5074a195c37d929b070644dc52a41d585661924374851d0d76173c8528d4903aa06ec3b541d585660ffc0ea851d0d76173c6a490a50b822d8437d86e916d22c443038d29226222fc88294eb04265a4ca8646bb8a3a0ffc0ea897912f6192437483850eda2d145b445cf8a3a352428e83ff0b8207545b0966d1aaa337459f83c48a3b0ffc2e081d516c22d2c5b485cf0c0e14741c29131117e4414a7582130e12170c5b2897b05661bec3748abd143259a48fb8b6716060c2c0d986ba9697173c0ea83ff157a147430385c316ca17045b0871b25a6303a50cc6bd143114762e783ff03aa25ec2e08b6105661bec2e386e9157a47a41838b030a3a44522e7c3ff0b8607545b285c116c2182c1ff81d50b822d846a985cf16d22af45a58c0919b60864607c3a1160530262e085c704560e741e24b4b856634941ff81d512f61bec3748d450a3a0f6499983068b9f0ffc0ea85c116c219a43848c09070a44c445f910529d6173c1098b4b07fe17045b082b30df61ba499b8ff516052d2e1fe83ff0caa19240e081bd1af630bc253848d16952cfe1cd8b3e98130ffc0ea897912f635145a2c38b213e2d1259fcabd04322c0a11fc5c30b8e097411f44e589ca32b2588c64f0c921b14b3c4af5807e171c2e2809f020e00c2561c1ed022d2866b378f3e9263170c2e38261047d147628e895915720e2484f8b108a3b0e4c1c38931213e2b0a272d339195107561ff85c30b8e090c0ea83c519ce08cc99884e51a5a0e2457a44e58b86171c1ff824303aa0f146738233056634641a08b3f09ca0e8460744e58b860ffc2e3824303aa0f1467385c104663024a6a933083ab13940ea966d0a3a08cc2e185c118121bec32b838105660e6c59f8af506820864663451d8df6195c0ea8381070a139415285c30b8e0ffc12182b30b8233841a0839f07362ae459f8b39168209c4347829f0a3a20220eac5c30b8e0ffc12182b31432338467383cb06ea075467283db195128661ff85c3245a08cc50c946c89cb0acc1ff85c3266a48b41198a1926d244dc1e584e519fe4c9c14a8c44a6d3170c11983ff0566195c37d838307964da467b8341212e2cfa9b4c5c304660a9c57a53358b86171c1ff824319ce337c1e585c30b8e0ffc12182b319c20f7c0ef8ca8a66759b4685533184662e02992c57f23ad4c0e9818d62a2d745ac65b42b385660ffc7ee933ca48b491422584491ad949169228d76a60735c42f48ceea2d732a42f48cbea2cb11fc20a505b888a112c6ad4cf38b86171c9984beb9aae172c66742b3a2ca45ac82d83ff0c9e19246bf82b302e2548c2d786c685672fac82d83ff0b860994134825f19b6342c67982b31a8a09fc55e823315e90ace82d825f19e6012c1348d0b04ca336c1228d5f1aee110c01d85c1260631d45f28ae304320acc1409613185e06ac651530384be33cc02582691a16099466d824508860bec82481b3037a07046478cbf185e35ec0a880dd050212347fe4beba0b6171c2e183ff047e2fac67952af970e4b7c5ac522d92f608cc50d516b8b8e170492b922d0c921ba49c8879522d548b68b5879507fe0e841ae52239afe35842e58cdca2d745ac2e183ff0b8e09a411f905b0b8235fc6b08cdd19ea172c604823316c1467e9a58cbea2d7416c2e08d7f1ac2337468785cb055e302a89bc193032a41ca84fc6570df65a025f5cbeb04662d6282dc5c307fe09b42e0922d0c59307e22384de87ff0ffc82d8793183d315e22f8af0983f543c1ff4bb38c9e192436286c9214a2bee136965495e309ac96c4933869e52123b3cc250916356228ec7a122610ffe5f8851d07fe459482d8767067e17042e18afb04da18b4925807515e224ca57dc64f0c922bec13486c70b421b1257dc6570df6492c6a2838b15e226640d2838095e3195c37d8c57070244da3b3c76715e20e141ff833f12652bc68b2905b0c9e1bec2e086490b8e1ba46a28395072e2ae418694c30d8a1b1c68585b507ba32fa566c0ed21bd1d9e1ff833f0ece0e14499c5c10b8624ca3b3c3ff22ca0cfc37d85c10b861ba49a6830d04262f945788bea8a3b0ffc2e085c70a3a1d9c1ab822707fe14743b3835722ca19542e086490b86307c925909f0c5a595422c84a3159a2bec5c88bb30712452e6118d31091234e2566c6550c92128c2e085c3226e332c6118d311a721224566828119f64de46a4513787160e5c561509f985e336c6a2828515f60e2c5614c1f8a3a1d9c37d86e9061a0e141ff833f0b82170c5f8893397ca2fac49991308ecf0ffc8b292af269a0e8cabd92211a89) (ReplayFast.packedGroup 6 0x1d4044845908ae00c41138ca3193e03e4649815704a61ec2588c6550b8219242e2965e831732440c580d51832023c245957e8317155c32a864f017e134426780430c921ba40d5877303162704588818114f9062e2e78c7b034a317432a864f017e134426780d50b8e1714604818b16961564a29959109b1302632a864f017e133c2e085c300ea01cc02989bb0c5a45aa5a5c1ab196226dca369146968b17042e28414967f17042e291650876035426c884b0f864f7257acd7f2cce35ca55ec5c1206d25a618a89688f8b16946b9476782c24ff22e7c051021a2c420bec4af0f890046008859d1ac100460be801083cf07bc581417d8b423582008cd5b157a32d40ad81e71aba00446348d5901be173c64d862b034a311c612876702fa510a2e7cabd196a356406f81e70c92195424f8d5b02b61be46ae801118d2170c2e281750aaa2bd40de85cf03f21f8c3e18b030afe160c21a8d5727ba311c0f78c850a1e4ffa581ca65151215645404af5957a079c65a8d5b02b635746128767286d2af62d28d6083cf004463481b5196a079c0ad8d5b0b5235820f3c01118d206d465a81bf184a06a464d81c11a62079c9a74a558dde1be450cc05100aa14ca4bcc07300ea4b62498c04f23b122be08293be8c57013c57a43c38b861714a5641e7850a0a0c60440118022079c68d825504a23022008c3c303ce346c0aa8011190a03ec457811d12f218aa457c1e71a3617042e382e5115d18ae07d80491ab2079c68d8155006e170c2e287c90f9e1f54854843726ca10ec6ab84310a1604b41888315126233a2008c3c31ab2079c68d8155006e01443158a190f9e295455e8c47008e1eac87487ef1606333417593c3023a326c07c801104362c446129443050a1d9c6078d309623171c2e2803d21c52c0e1e18d5914aa00dc31581e71a36055455e8c47008e1eac8748a190f9e014408c86fb0b8e1714374804116060b94184811d01f203f40188c9b013230946729442960759b468085c1061e0a546744abd94321f3c02881e71a3605542e085c7157a33340209399193603f408e82e504552af650c87cf157a34041e18d5914aa18ac02881e71a36055401b82eb2786047464d800700224e643d5803d0fde3094140821a957b079c68d966d199a4f0c64d81e10005295606680d501b6037c6238c25196a025c9604a19878625e41e18d590c56079c68d8155006e42a40258ce9143202244364a19806e0f0c6ac862b03ce346c0aa90a9009a355c00385c30b8a10c4b45850b2472356a315c437088e10ec5888d5a8787079c08c86fb0dd20f0c185966d1a02346c1ef8a548787079c68d862b078632d2315c1e71a362af45a28ccd0c56326c07e81e71a36055450c811d0f9e1ef46808b3f184a0a045814b3f9a02079c68d81b7167d2d162e085c704552cfe1ec8d309607024406c80ae9433079c68d85c10b8e22be175822b199918ae0f38d1b0c5632d445782e9034234c2457c1e702321bec3748a19184a2c0c666830b115e34c41428ab0960717042e3822b03ce1bec08c86e9061222be31588ae943318ac0cf8cb48c57079c68d83c387be358468086c10579079e6b0862b1a02286465a80dd02a60f0c0f380370b8640642d78d5f1ab6095c82d960b0a621ec4642850b07ae03e40b18143064a3532561c08f015d286650c81e6915f068465a462b83ce09a407a82c50d8235821e1c04b169633cc67441e782321be437d85c70b8a2cfc6748b451a020f0c65a83d71a9a0a54623804f03ce18ac01e80e3012e00c456180c28c57079c1e18b3f19d22d146808249009618ac01b8c2519c243e20f3cb451a022cfc6748037009625e412483c3196a054c6ac862b07ae353414a8c47115e1ebc42781e722a23ba21e1cb451a020f0c4bc87cb21d23464612819f1936521c5814d19815633849b780b719361d9c0d18d5c99c317042e3828119c12d161e187ef167e33a45668c251a3232d4b368b451999346659f8ce912f2012c315803702a659b46668247284d1db607e876c99cf195432481c3093e48fa672c767181f06bc6ae4b6781ce437a5b2c5c10b8e089a5a2cb451a620a149bd4b45984a0f0c4bc90e9034206ec64d8d5d0ece50024bccd5901aa036c06f8c47184a25e465a4b3f84be21b2315c4370c550f0e3eb83c316ce33ca1e1c7d7006e33a40258b45078632140a58c0f167e1eac5b28ce71ab12d961e18c8501f633943eb845b089e2d946ad4ce781c2037c68095cd196933961e18c850fae03ec37786fb0dea170c374859b1ab64d1c8a68b65a4f6355a59fcc850b86171421b862b15f6357c21f8d570862142c44f462b8b82170c67243c3878618ac68043c396ca35341e180cd01b203740698c25196a311c04b81d901850f0e674824916ca35345a28ce9009600dc2e085c307861eac21b8b3e8787195c0a98157196a356c0ec93b5078645c41ae4ce5a7ca4d925b2c163168a33a414995231a0122be2e085c30d421a8c3138d5e8c5735841348163168a33a402580370b8622bc3158d5f06b64fe41268d5b02ae1eac0668b651ab2311636082c296cb1bec2e085c70dd2037c06d8cb5184a530c80e4b4599d22d145b24b6981be07e25a2cb4502a6055c5818cb4968b0c946a683110ff200dc2e085c716d2303c5a28d5f188a0814670d2571999311614e8235188e)) (q (ReplayFast.packedGroup 6 0x15b420a4b4b84da42b25a2c25904a6347c9b08cd2957b17042e186130c1a2822557c44709b2438429d4183802217042e29411030527761238cde83070044b42818293b3037406b8c1c93ab056c0a68c8a93a3143c298486d809a012c67542b3804a04e406142179812359a0c1c1830566004455e886d267a020c5578b65042d22c62c2885f8b02499a10bc5c10306193c32485c310be27744ec8add17be085c9c78be721be1b1a10bd2451aee35c466d815b01be4acc10b87ae90bf171400885c1082a0cfc92281830b8622c44ea89d115b62d145f0938f1aee35c40ad80df2566217c3d7853b22262cfc5884b45968a170437492e70f222f8c0ea83970d164b825a2c5c10dd2199c3388be125ce2f8a458c705116219b4334866115c22c863c98ade90db07dc2db42b380222abc5b282b310d92abe044933c90db060c5838aaf248a00444368c53187e30e412c8039284e013455e8c4890db060c4368aaf82b60564690486d955e060c5839245002219542e086490b8a21b459081a52cbd21b602381830022170c0fc87e30fd21f0c92484ab208621b4854803919a64f74667486d848a21b48894b21808e328c64a8c9304b200e4a134b0781be4e5a557c5c70b8219540088b450dd24cf404482270df60c2c3248471008601d483980f90c9e40dc26784a503064ddc4368c3b164251b40d5877318c62abc5dc8c531a8a336c5688b06955f195432784cf186631ac6338c6f095e2aba590c5c70b82089c436911316422f245a54bb98b8e1704113886d222649145dc80df0f612f2661d9377248a50e45dccd6d0e72347a590c0370072317a159c0110c924cf404182b3168a11c459081ef01852d2e9228d771a4a328c6b48d7118ea336c99b804d01be00dc12896129643013c00880430c922d1423890730df64cf4b3286f9022e0604a9e42b380224cf404181830caa170432485c5082a129423881bd05662c7e0f980c2962335dc9d08d6895e3025c04f81cc89d7170c9be860b0c262cea0c1c1830b4a13aa492c0ff26a5060e0c180110b82171461b94112d0a32fc5788ca704a600e402780430b86171c65c8449124a530465d8b1f19564e5458880e116421fc4a4a8c7b020a41cc04b88031696097c9ba4b4b9952489417290489643038442785c10b8a459426f4b1fa98232ec65f8b1f0e7232b258fc925009e32e458f80db1832025cb4480e70c56195c37d85c304d240e4226916b018616140f981d519660e0c1d58b80963f2bc4653968919522494a608cbb0c5632fc65c844904a600e402780430b8e171458f8c19012e00c407c810518f60544b188311062a32b40b49522963f32a40258c91197e32e42248ca704a600e42e085c501222c7c3d590e92856105258fcc91012232a4a608cbb02ba05446568c7b168a11fc82482e505f602d41428cb0924b32fc65c844918ba2c8460c80db124a2c7c0aa8157195a546c65d4b1f95e2329cb448ca9009632fc1298039008617042e287ab21d22c7c648916528012c7eb448ca901ce013c2e385c5013e4e640188c7b01f258c418c93d51965249665c8b211832036c62e8cbf08922bc465382530072013c021864f0c924e543638803124a2c7c9cc8c7b029617042e291651ff92c7e4928c1918ba32449b787bb0f5e055c58f4b21809e17142e38043012e00c407186f90df6030c0f78181022d2c7ea608cba962332b439c8cbe95e332fc5788cad29821ce465d4af18b82171c92b44eb89d63302569c26d20710c0e181934089d70044a6080112b8600442758599267a2b4c99e80890caa1bec2e086490b8e17143748415094a089c80e44ebad0a00420c5c64f0b8219242e1862715e21b220c1c0110caa1bec2e086490b8e1714374818303164cf420a94112982022422a85990b4a13ac58881b7044e0c34569d35726892b466b884af1ad11e6633683912269062e2e184ab208632dc2578c24830700442e0818b030640dc65b418380225a143cc41818302060a3ccc0110b821714a088b1f017e193c32a86570df617042e18abd099e35a45908b4508fe067c0db967b193a34d41c08ad10f322f245c0839115a52b465e38ad107222dda3ccc44901aa18243cc84da96432d2c5a24b1f8b8240dc6b1418b8022062c6129685163e2c460d881b516212c7eae196851ae210fc20c8c6f1772354458f8b2118b60a746774c5b847e0c44194927119112c866a882971a092c7e6a886550832193c05f84cf1a3e2c7c1e98d04963f347c6378d710df617042e186e92cda334c18582eb1642182c58f4bb998de195432780bf099e170c2e38c5b208e4c0c2e18bb898b735c402380bf1a0a4db412b8c5b298235b40ab8c470f62322407c8c6983b2513a62dd4c11a3e35c439c8d6c988f052cb054c0f8b82170c6074c25ad0a32e2607c6bf21a92cfe1948cf28317004421d818b167e32f4ae184d101aa17042e2933d082a11fc24d8c19011e02c43e0885309b61a849469394967f062c59f8010981335d42878c8c967f195420c864f017e134426785c10b8a2cfc20a8b4b8ada2c4259fc6570df617042e386e9033e06e4b3d81b703620e046a08c7324b217042e3822b160e33620c5c41909a210ec06a8047002219242ab8b3f03162c440cf81b118b62d142388b4b26792c1e1768aaf960e2c8c1c88aae9697010c2e085c70b8a) (ReplayFast.packedGroup 6 0x1b433186850e0610ac2f687191286466446483850f421f14b0294b10aae174c4e545ed88561c0c03686630d0a1c644a1919911920e1446285ec88571c0c40c806d0d0a00fc01e899f12c610aca5991a913960e142ab8191039910ae03686630d0a00642ac882d1836422cafd895f12ce10ac4b748c580da1e84945481980da198c4c1879987160edc40c45ed8f8a24f22e9c385007e00f40e68191244101b64f188c50cde0104021806d11d6174c33a85e1188e250448a85e50c0e276c1cc8ff90e321a4c8cc83a5077217b44b145d3922a01b447589d3072e09c434988c50e8e44c436f88bf220a552c24185d3128101b6462847f00da21ec48a89d30f32260a036c06d002e005400d951e91d71c2c4a048c5918a245240cc2751031231647580ad133e30fc4e98709072e0a9c1d888c52d06260c19f82d5214523ae4f189410d260e6415393cb0e0600f402189411ff222dc7f2899f12c62314a6d898311d626c480091551389313e33a8c46989b22dc7f291f4988f0104021960e90f702b443d4c45925624c448e4c43875e0ad486c9322987f0104021867d0bc930f686c877c8d4f1a143534c39807a01040218ef71b3e3d7414287691e8d30de3429076986b01246234567807a010c2378567275130ce33a85e0963f0cfc58f4c2b807a01040218f031b560a0479d4c2789123e3260dc4670ab2461260cc04922bd305e1d7834707c13056331876298271224a214beb8f8a53a249ac347069e24d25b8c1591c6d264e4c58931132525ae4b5893112e92c7e16990a2960f19a4338891c93af16e484187ff227525168bc874292631c3cb0e485b87421f1605682d32ba51bf602980510dfa1bc419e44e5a88612bc87543c3806a011c9a843918fa24f0a1b4c0d5287d08fe28e80110df21bec2e085c70dd21f1411f8c7b0362067c0db8c59022e320c4988c3501a60da463f8c8f298631f480e8bea86d308fc06a80d31912303c63f423f8f8a1474066801107fa195432b86fb0c921ba411f81b1034a06fc0de8c91197a1dcc6588381072232e424f80d5090e30dc498812107862dc41b48b1f19650f0e658839516290e463e2823f036214742d08cc0847f1f1428e823f033e06ac1c88cab01a6038461b948d19710e4628e8cb118ba00441fe86fb0b82171c37494c3182a329c1868c17186d08fe1e187c50a3a00441fe86f90df617042e3811712620e4461b80d501a632e4655845b2986303c8cf80cd0f8a00f411f851d18ba17044eb927121ae13921c8c6f90df6045c1e187c5037259ec1c880d50b62216a1c8c6fb0cae06dc1c086f90caa06e42aa89310b82171c6198391298630f42d8936c872324c40dc8c51036e310cb3d803d0df6171c2e286e9203a0e421e1c7c5007a195437c86570df617042e385c50dd22c1ca618c151832045c60d81b9036e59ec80e855507020f0c6198c5118860e4661c82ed128a2c245928b2d00620e442ac80b915890f0e37d87c5160e305460c8c1b036e06e437485c70b82530c80e967b0022035442d8c0f078635dc6388cd71a7a2fae2e5936a90b71be432a855500220ff4324849f1ade07f458143c38b8e1704a61801110b60f0c6078beb18be4d6ca248c7497d700441fe85c1182635a469a8ccf17d64daa609c0fb1825306e28e805f1976317461b80fb01aa046c65c87c910b60f0c3ea927b196d30662e385c1298600441fe86e90a3a1bec0cf81ab18ba329c61b8cb1061a305e17680d5164e32e4607919e982b1f1401e80cd0df21bec0278931022e06048bd4b078a3a2c1c6558cbb18ba034c07080fb186e32e46358cb71827143c60a4b078f8a1be437d819f022e24c46098c17189e143c5834c178a1603540698d051a0e0f0c2878d02960f30f46248b0726d9304e0318c1301a630cc07d8c15189d24c601e85c70b8a24c260ac0632471304e6838c6113b303ec91c485b8dde1be44ec85328f8b304c3e2859b01b6147465c85b31ae51f1660980db0a3a1bbc37c885b0a6615ec62d87c51971216e609851d182a305c60c885b0b4631ea60cc5a31975216e06c851d00be018c00885a3195632dc607968907da143c8b58425107a216c29d4c17982a304c06d851d00220ff432a8649094632e46448d631ada143c2cc80111ade12345cc4c159826033c06d85c30b8a0f0c21a84cd1899304e28e8c1900220ff432a86490b32168c2538c2d1852121c06a8c1303ba2992583c3c313b3113c9a3451d80c6004406b80d10a3a27649b18c13181e5a246178c1b18d6309c1f685e9160e3054a468c1701fe30ac212929f269130ae6358c270a1e166c6154b0793b2035c0688c1329324d8a4ecc0df13b2004458383fd19ce34e40668b1f07a2354258fc097163d276606889d90b36147460780cd187e09a46228c54987f313c6298739187d0d0e10280610ff61fd411a8343276108fe029823f21ae498a642c4c118b531ae2628c5b8b861714a314c3b83da030a607c45d181d276604b89d888430fb421049d9819a131c063451d81ba14744ec80df1a0a30ec99f804f007a025c8398c5b03e633fa62dd39f18b606f46304c5b824e1be437d81192b8130eea1a8c7e984b482ca004c0981fa4e9a5efc43b2151060e21f90a880230044a608182979317042e3935d2986444a5dcd44d0f552d96073948a8307060c00885c10b8a))) (q (q (ReplayFast.packedGroup 6 0x13140624485869e047a232c16b281d10c604180810c5d0b4638e8687083e18342f5884709650a6e19991f1066d0a4614280b4843711042248fba823b1a1c43c884909a6467204ac297052a3cb203ecdf31bd20a4c6ff40798f522f9203bc0771db20f4c763407787be58ea036c1e32a55010e05682d9061901060e89326807f0544095403d9d8237642578ebe8067005402890fc8037187c3614019807612242209182802f16042164015802a006400d890c802b005400d88d30065005600b80150082010c32f92a1160d00ce00b870307520e2c13a801b002a0b9401f803d006601049e6965d117a22dc461806d10ea40243d382ad05560dac16386db059e0b44851833f07c61cf439f844b02b642a43d687ab0f9e1fd4874811d04364dc46c4401b84e2005c1cb86710e1200643a2801b00ee0ea4470898b0b1e16e4898897f117e22dcaf4957510f253b44be89870ace263a03bc01b054e005c1cb8019002a01dc4c59683067e428c169834712b901de13882a7002e0e5c33893cd00db005445b88c320121e9c1b583e1058e0cfc851401b80da0ea400d406d8082010c00a80ad0bc6181c9508675187e09c41538017072e19c400c8745131e25f434484852632225c36887a1100219049778762803701040218015254219d41538017072e19c400d806d223e1d7c4b888c305a61e9c99d90a280db1c0c00b401b8082010c00a80ad0bc6181c1538017072e1a242429319112e1b548f0401990f6005200bc09500da01e450f4015812a006c03e84310f8a1c2403b82910c0e005450e89ab11d6283c3048a152b5610b42c688fe802b01dc4cf82910c0e10c447580151246184c48e40158e8a0a4430388eb160e1efc1cc80150d121c2c01e804328ca13442b684a8802b09c4148860711d610c438480150f8a1efc00b8019003626f45058695054e275c234857714050a4621889e30f7e02544f3828fa8aa4a2a03bc7c500ee26c203dc34f238501e62c288fe80ef1c243df8431012a01dc50e870b0afa15dc4fc914f140501de03b807d08621f1423f84f70e12005406380950032010403d84d3051e01e46688cd51bc223fc1488f0f279e3bc416182951df10a46332829705364284af4889480f310c403c8077007e01ec16182af1c5901e63df843100ee01ec175807905860abc79e407980f201ec1b2428f89a6199403b807d08621f1423f84f70f7e00fc02080430e8a1c2c147875f0eba0a442468f1105da391a148c03f007a01046c582ed1b2d0a3e26986650d2a119403b807d08621f1423f84f70e12005406387bf003201ec45f88b7109221e435486a50c0e0a4425a8c4b083257a4ad5828f047a379a148c4d30cca00fc00c804100f60a5c14882952bd233b46a78c6d19a208ec19182eb1a39206638e873a8f8b160438447bf91ba01b42c2895888632504218870980da27b2359c731077a441a218c07b00f20d9421887be8bcb0e948684431872a1c2c1a78431226222f443a85e50c0e1cf438e857d0b0a23c22f2c431069e010402187911e1110c60208043086230cc218834f0d3200f40218791263e3e1c6d689a5091212347c685951f2d10c61a786b30f2215f4384804300f2005c00d804100fa313c2f2853f08621b947c9910d258e466c4e246b3807a010c33c86750d661ad44d28f87184e36b23dfc07b00f20d9404a80190082010c3df8a0f0cea313c2f085e5047a285430386e50dda43344b5911706691efe04a834f00f601e41b2892b00820a9c10c910f1de91da67a78da5050a3bfa1d9c27507651c262c288f6894f19dc34c86c4812b01b404a878f13d90256887807b00f2587c1b28931012a252c48e834f054e3d1204ac0952c3e250204ad10f122a0104891406d812a129c498806d29e61da44c9891d2bb61c244a54769a9e6129c498806d020652f44b5885b12951c261ce8bea812b02544f144a780da025450e82af00da24ac38c806d012a287434994f32bb657445078955119a02b443c84858082010ca9d85e30cbe53d2241c48b1eb510ae165925c812b10ac03682a70e121c64ae888d10f4e02544aa8beb070a305c45d8b1f12e902563848931012a1f144a540958e32574446588750e1210ac88782a700f201ec04a838507122fac49c8365090624d4ae488dc89071c140208c2b1dea172c39e409587621a4c21587192ba2233482690cb0b7219b47f780950cee09c4153829f11a21e9c4028709221e00fc01e8043182e0f94145828903ee03442428f4717d6120c49e8571039d1216020804300f601f42428f5f1546120c7b680b124a61efa242c463007a010c3b484a7103212142418c3890330e8449e47c587422faa384d5db085710ac036892b17d619dc62289070e0a1c64887834f2ba2232c43a91730e7a247c30386972aed17b61db869327a2174e4119458885701b449583b10742241c1c287192ba2232440d88a5073e2432036c5ed103201b41cd87c480db10ac384806d0d0a245415488c50aae41ac30385d311d70104021955e918b00f40219579095117b6215870900da231448582af0bd91c263808709187e274a462c06d055209c421586630d0a00f402185ed0762431c1cb94652b8a422445f84d10e2e25bc95d91cc8bdb10ac03686630d0a00f4021908d07722334afd88790aae545435445d39282532c4e9442b8762) (ReplayFast.packedGroup 6 0x3b6602780e301153b5e0688e069be349349208df09b7311546dc4d8381ae03446c14eb783fe08040454ea587aa3a3a1ffc6630e060ffa733cf451d720f547ac4e559bea3ae4717861f1d2536e60778db89c8f0a948a283dd07b23b1a716c0d31bb937fe87482b90f5537ce02a844d011537be0b18329028537a614080b69b9f011c6e74de181a603646c04dcb81f604b26e3c15302fe047a4e8c04913a136e617f94469b6b3bbc1ee8faa8617171c32486fb23ba0c2a0c1c04d030536ae08681428ad319e42b44d9f8076460a6ccc487278d365e22083ed1905128e32486550945365605682f70dfd362e6c58d9504ae09247924d959b163c641268f429b17092c12c82551e39362679382491e89358619295fc9abf023c64145538cba154ca994d5da526159a5efd1cf00610d2e16d8bde863b0d2c18e81510e7d25163818395069e25149e64d5b9b9612bc7334d5982aa1ec26abcd571ab236ec2438db49ab312242458fc69aaf3f046db848d1fad35566fa84af1ec1354e6e284af1c91353e12882551dfd276e22080048ed31da46cc89da98870d1c621416d82da03cc1464d4d8ce252ea69ac4870882036c26c884f109a20bc874902f27d134c612c803702aa4a3a694c15702b605747094d258caa193c2674d1f8882558c26c4d1d81d2013c0b8828c8d7f03d435f845d09ed346e2ed90329a330434a7b4d05a58a4c72681c8752c8d340605691b8993b455c1308c9c99e719243b54cef81ce022a676c5db25d511ae235869f099d0cce0288053066533ae0298261011533a627d8ad699cf0a142e58ada99cb3a4c75186a31d4901e65978ae300f22e1a670c1e10389337e01d8039006a365266dc0ad05aa0e74a2d4cd78e32591a66ac6770f2657b2669d35f03e9334616b8226999f1c0cb294ccd88ce153265ac79323e5064e171819306f932ce382883b10ea174439e8cad84260cfc1834ca98ede1dc4376921489031a1413982b507560e243bc8c5d24c222542404ca78c3a5792651c09102f1327e33b86990f1a1b0a64ecc7d060e0b5c11d4c9b806a03648544c958cca21e4240888a9927036ca004c9188ce1a1483794e51199320ea028489253131fe07f817a98fb0b4c1834c6d806e054c06e879c98d7147c630c1db230d317e131830698bb09cc34282b52bbe540a36ec3a90db9316e23394b10ab2414262cc0ab038d1d2e3c78a888dbb0e2c3a5425b84b655a22fac1230615026e04d80bc846f08dc31095c686df17d480b429f8dba09d43a286630d120abc3b188bf116e230c8268879111640243d39461053e569ca90836f07ca0f8406a84ad049a471a627c7492be102e624b80b917d5312e2339184988f3c5c78985e91de50d6e132835a988b13d48c6476187160eac83088c910361e843b086d51fc51ece1cd87b2987f22d483a915498770424a8c4181a6f60bb43f987cf133d005600a8180987300549cc4c33802a427a615c0152179309e00a943a85bb005416e4507802a141a60dc01523cd04ee00a813a97d7005483d4bdf802a564a24ec0150939065e00a8196977300548db4b73802a43d258fc01521c92c1e00a94b895930054a3c4aa3802a435a519c015201d28be00a93829453005498d454f802a153a50fc01523c5140600a8500943b00548a44a15802a4502054c0150151283e00a9078941700548734a03802a434a282c0150a0911ce00a847293f3005483949ed802a40b24f3c015204d00c600a80308117005404549d182a22742241c9e709063d8c2448f5c8907123424149e79b4636842438d9e93c73d2c7a484af1bdd276e6d882811e191ece00a909f12fd135e26b87b31151275e82c912893a7005422d90ce9397125c9ec490d809a2432006c24f0019271606b925e8dbf1d1436f49b180722dca2a5c7050a95208638f882093571d24b3149678cb2259a1b4c04706d124d63828934934b02b480f499f82964af24c9c0fd2711031607480c4884310e4210498f872e423a4c5c0e71875129e3c684a6930f19d456444098cf210224c1c0ad237d25fe05691ac92fb02b49674975815a4b72183c0ad060d0c36056830c861302b41844715815a1c524b8c0ad25051b9e37386e90dd61b94180496f815a45f24b5c6792c59259e326917e90231c1c40848078e0a201a4b1c0d727d9257e0568ff492bb02b480e42ef85960bba4acc7492ae9255633a94ae9297199c97b47b38e0e1eca4a0c70525a924f676b8eb692731c64a6e49358e32537a498c4f32511006601d93e6801f0fbc9434009802a117c13590e6800b122400487bb01620014007801892570fcca084923923a247e2fb914c923b02b49e04915865245d2486c0df17bd242e519838b072e2892483cecf07aa3dda47fd25b22b523de00a86572d0d23c6399957291d70e7c0c748e18c8e192c26748dd80aa013c0288dc7095e3952469c0fb02964ad2462c6e50dd614ca452c22520bd21ee33d833a90b70e740c7484782b6056439f4801945e28a420f8a2c8f8b07c40a0430b815a0c2a3dfc51f23891ea605690488e13058c088927f027e051429792c48d4b1884892428d802a4e12006c281051a003410e4641806a2ee230fc0d1181118266d68dbd0e7236e22b3c3ed08721012262c2650dfe0bcc94185d90c624f9434b92fe896b08149d8860b046912ce1f693f2818b)) (q (ReplayFast.packedGroup 6 0x44c2a983f914061bfa272c29b0d423c24b1c81090b36167c9e9859d09c90266084829b01324eac05e44e59be23d0443993f51c950dd65818e0b1fbe3f5c7e884af0c1a29e214dc109053616043c4429b8a9604242ce86a10b0a15b414d8f0b0b3e43440e783750b363c2c396869d0b861d3c25484e5128a16048cb44e5895219f42eb95992a650a6e2a5856d0b3616742a5847f0b0a0a6c2cf84a90b02465cad58d811b1a2a647ec8dbd1c1a13947e943f588ae12a214dc5850a9604249e9859d0cfa3c242bb85810b3e166c2c983f5039e4a5425488b308ae14fc0b8829b06ea009c11e86a10e290a6e350878b05361b947f990170e2b18a47a08db71b1600d44f1454b82121a8438a85770b02161479293f71002588c2a5894588be52022a5c1090b3615dc2c085850b261c5479288012c4616749fb85352b5655046ab854b14c520062c985810b0a15dc2cd859d1c351c562c9859f0b0204240e7839f06ea0e6c38a8789a756522a38ac59f0b3636042ce90d10b2616142bb810927a614d44a287151606382c6dd8fd71d12134c0a690f08e2b364c776848b1dcd17e606880d71b0d178618a8e808aa31544a80421ba97e1422084c21b0aee16042c2859b0b263c440b585f90f0e1e24a05816b0b3a1d3c3508f09275617ec8c8853f1e76115c25481bd20da0b142f08715153230ec08488008bc319f42f091df044a00aca8c48019eda3eac78b88011fa5278e6e78d8d1c9e3b5ca1345f98b0a3c440b585930b36167c2c0821b0bf2499ca0784a88bf31a84782859d21a217e42ce918702d611fc29f8457095206f4836920d055e242c7a58f491d5e39944f1843b2acd3c462c2859f1e22160435092671e1258e42ce82af1ca93ca61b3912a892353042484f1b895219fc8c084a508da104a788c5930b3e071a6f0c0dd1bc1393e0a681591ced392e7458e6b0d463a126f8cdf11e21086e2ce821b0b364eac2bb85850b3e164c0e481cb02d6391c2ce853f08be393c3508f049c8f587ca1081249c67092c7944e2387ba3ea2400c27f100138463c4865c9b43391c6d0421b8d423c1410d816b2816164c2ce8e232302086c2c291870b3e166c6728f092b52492c0de8e109c47086c0b5940b0b0a164c2bb859b0b3a393a708cdb71e8238cc6ab94369b6f36946de86a31b6d086e2c9821a90e7392c717421b8d42086c784859f1c21157606f943f090e21cc2ae4e11ac72071a10dc5770b0a3c6c2cf85850b024eac78486a10b3616748c095a923f233947a081c72c3e499c829822d017a37c470f8029004a4fdca898dcf04363844a138c091c453c6e2ce8b03055e3daa727cb031e35392e72786a31c95386e5818e1b1fad3c6e7eb8f6b0d463f7a70dca7509a6299204ace1b07be38ea03ec09500fa3c6c7aa4f41a04a3ae279fc67f09493cf604c80bc9e77530432a410982120bdc11386ff005e142232ac6490caa127a668c3d31d5d0c16182830897bf4cb40c98bde860b33441824f1b853a3c6a1fad5ab07ea465c55349f98df61be44fc4ac995920c22796c1052c19373e0248dce9da7299c76994269e1302247844f0b88be18bc784c0850a7d3c1694686290a7d36ae0b28daa9dfb3d0449e83d71f0139d61eb83df1b5138fe1358cee812b025403e4e0f9c7e39d25d6c6130c1a2eb21fad19307e91d0e7088e0e8bf3114421943f58e9e5514ad583f50bf11d063a086cf0e850dc613983709de31984382930526110bfe9f582ff033511ce23984ce9ddf0ef49094ed3888a10fc7dc4e3f9da63df41e88f709c434c4477883df07ae3df26c8ce211b2238fc1758f0a9c533c247144e219b220ba41738e209c7b198c986870b225136467828e3505da3dc2013c0271c793616112820b1df918666c28d908437186410d8fcb08723efa769c3d507b63e6a6e7c04d1b9d387612a824f1c39383e7798e0f029e384a765ceef07ae0f7c7c14e759da63b041e68eca9c6738cc0a681591cc61a8c73a4d8581ba36126c8cd8501c203646c84f25805254d2401d19f10062b6a78ec011183a33ec6858ce719893c661e88f369533184c3068a98843710ec10d4e3d8056066a553c64d154d38ce0a681591ce10a6e398829a93f3045c4fc4e2b9b9238ac71e8e329c73037c024814d287e50926e4d4531c7129ae0248dc8928b29b43068a2714e228ec333894494cf037c0fc87e70fd21ebc486821a8a9729b4535854b14cd37c606e8df09e2338b46f84f0f81be03446fc4f0987be0f5c7184e399c72047a708c1531c2138b60708e2c9e07029c0184efd8b8e1bfa736c25104b23bf271ec3d91c790fd61fa842c9b93012c0238dc89cbf1fbc10f4e5d80a609740454e399cbe39741768e6c9c47388c71c82531c39388e12882591c45397e17482eb1cbd3be69e28e92800b1224a0280050f76185441784069def036c0678e0696e334a45b84ed781be3b5a641c44119053bce0aa81530296394a759c44108092b0e6db8ac31c0d37769c680af011e380a677c04f19dd375e17f80bc9b433ae47a783db1e8936366c68fd9087e3f326c6c44908763f4a6c2cd8501ae037c6d04d859b1a036c7594d839b06375c0678d8c9b0336146ee80db01aa36026eecd91019e37726c2c0d701be03446c24e299c52389a778cf3d07aa3d42777cf4307aa3d5a714c3d51c5138460ac814d1c21) (q (ReplayFast.packedGroup 6 0x131ca3586c89b47368c5c24f0ba8fa07d26c4cf0b1b1138463a983791c2128de1a78347146d3cee263913e866f3cec19b4891912257727ddc7391fbd3b8eabe876a9cfb1b2c95286c89cb33b8c7398e591d852f7e39b8338832b2f7c0ca80308e7f1c64976873e830709340c144ebab6e59cc27546a58bf23bb46c940c1841e42a406087db113d0a8634982a085270a4c7ac8f1f053a37d2060ce811cfa374c0608e8484771a9411d4fb98c9a446a120c6c90d961a5c12046a58d4a090a7cec43d08863ef2719c2591c653e4622384491f213e6e12c82531e01280e2fb968e894b4aa42528a03070539d673a8d9a9c8305740aa8e409c3305a491d4817869e205a694c4d9088e3e6a5b8cb711a523862771c15b1dc53866761815502b238627cdc44108923f0a23bc3af0e4a43cc23b4aff855e55ba40bc34715fd1ca6394868f102d3dce1a787191c393d4e38c834f05960eac97e92908d3b3f9c7a945d387623d4c7f3877a823b1a74396811c876f0edc2e990da9ed31c0c98b45d18cc21742724c4fb1c9120461a7881090d313ec4344e919d223a3219ec33d066e4d5c4f64ae5854e2b9255ad5d111a21e9c1d88e1d07ca3d4c157834f15693d8e1a383ad07c13d761388c4e902f08cc1d682c90682205a7adc70326fd3d5e153827105113d56277867909493d4e1d890b095d7487c60a8aea9ea3199c154827105153d3633b87930ed53bc63098ef090ff21fcab04f4ba5ca1aa405584632c4d3d263c98bee8cd711a43354635874e18d2437c7030e7518d638186348cd721bc335836c9b47040c5ab481f903e368a31ac2cd0c6a1c427a3d0090752560c8d346358c6a4154286881310413d0e1a091b4853f0ea414f47a388d21e8c85d4f3baa2e0cf208ec66502393ca689895470ebd0ffe30683fe90d311a44344f078e0613ec62d4e179c2e1b221b6c3ab06da1df254cc9071f3d12f625e961a861f2a641878f07049e3d0a78bd0dd0cee0af2788c0372376264a785c24b04aa3c7a776c5f9019e377a6acc25501a63562187c257061d128e00883fd09453b561d69270945328a42aa4551822a1542766c2650449291e523838b072a28e21e6ceed1d9a3b541e68ec29e0b0e249b74f038c4a188c0454efd88aa468a752c0910126361a1bbd2b706ee09e408b80309d233a441eb8ea49d233a441ef8e949df719dc3b84ef588b233aa764c2d306113ad6aec8eb51daa0f7c7a940c5818a00a4a194cd18c9a194c36343cf879e3b246688eba9ddf561c7a783d11eb13bb67768f9d07aa3dca776c3d107b63dfa60fc851183d3b9e0838030999b13ec6664415882e105404493ba9dc705440ae8e529ce705640a68e729dbf3f6c744850f1fa13b6e07f927a9d6313ec23493209d573aac76f4eaf887e3f22745c0ad25b539b60778f3c9cb3053c72c4e6788aa113c1fd4d8b8ce2362a732c7051cb539863838e5b8e32431439e4e4f8e0a1cf2724c685200e1532530cae107122e12523ca61070e291a278c671248d13b627884ed01151abe3578e48879f393c1e783cd1d59393ea9383d91d61392e88084dc9c931adc716c0ef013538ae0818bee9c47192c32886c89c3b0ec489695d09c2f1a5c70b4e1b85d60a04556493d927a3bf47624e179b925982614c011091a121c614418b8c9e19240c586c29bd31c641d582cb2c2e3faa6f0c171216d373e7408e8b0bd23982013c0271e4a04347814dcb8d224b82310c6970c4217f26e4c45f08b61b2a60dc011088a10e46b442d98e0e2cb2060c439095e030216bc48902f909ee16b82d904f6306a6dec0731b7701bc15d4db78cf2572a6d1c3a921b52b2e1538aca9b1719a456d4d838cc24bea679c66328ce3052149ce1705260a5c6f547c787da10e42124421907a1092187c25304b2362c1878ef48183083c3d790130f3a1f1c41e80c10842380a005c7e30fca1f54874800b0255339e07f934893b7036c4ed49d78d0a275a42fc15310bd2dc60a98b7098ff03646f44c3b81e24c02240c665090112ce21c84b29873091c9344c258296372a583c7311ddd2a6612a8e6c94f303747164a4b848e52424f1c46d2bc523de37d88f6928b013c61c48778d1247320ccc70f033112d612684b48c83035c32047658e161d9242fc0d721e1200632d8b068f170eb41d48a4a8f131ba467943139eb239ac1898f4480ef01dc7334743812631fa38ac0db1849174643b85d08bf7418c83386a68bc3533c1e545d985ae0c1a182c2630609154e96586a88a9719843338ada860b0c1411644e59dda127e6c9848d1db5082e7b4820b1b4512467118eec87f30f647cc43f581aa03846fa43758c262b6a17bc0d901b63d92084d03505ca042214dc5e11e6105fe6f08d82821302440fc87e31e520e8a00cc109003206940bf8109003206a40b5853f29420fd2105cf4d1df6339c7ae417f80320424083816b024a14fc22f91930b3a06a40d394b70b0a16049d5915d0aee17ec2cd837481330bdc133820a8033042414d801903d2217a00cc109053606b4350859d021213942c2845f0b3e0a6c9e9874f2bf23c249d5940d1e1615dc2c0859b25b247e4868869d0e5a06ac04c847f0cfa0b141fc8491093e13246f887430a9605fc6e48e2b1c5e392470e80188a97408c72d8ee311a63b6a248c491232e40c430243f98cfa4a042ec8aa7093e) (ReplayFast.packedGroup 6 0xd4c08b939f07ae06f460e41178022173c3bd8567119621d47274015800600441fe865504fe17042e18117002a32fc65c848726a9005600883fd022e1184324864f0bd61b1c13f8fd7000619541da8c2b1fbe1e442598473000630ac32785c7002a14744368003185600441fe8655007607240e3954901da34942c881f1284e23dc12283a300660c2a259c0110dde1be42998401179e12cc6b68c711aca322c24388d28967000c615801107fa19549ad8fd10a3a4e9c9fa80fd18f1045e7ef827f0bd61a841da80110b82170c9bc8cab022e079e65b8cb90966121c3fb884d09bd045e2e185c1076a4de413f8fd70bd63f7c3c881e7022d11ce2bf8b0283cf000c61581e6802b0054086894508e616420f3ccab000600441fe86551fc6079c37ac01100763124b3889dd284d045e7eb800300220ff432a8c2b1fbe1bbc37c85331fa2045a2e7c00300220ff432a85c31ac648cc2438b9e822f321c65580031856004401d864f0df21bec2e085c30b8e071c08b89f91fc6025c2398591284e07d41228c7b13ba18b41918fdc84ff0ed42d08003197a35d40ad8011088617ac35083fd0b86171432a8d6f04fe10bc04385cf0dea3234082852d24fa514237ac51d000600442e185c50dea10d428593ff194206946168489001607e237ac51d0956392a2e7c003197a147463989d9002a4fd4646810d28a110be37786fb0dea170c2e286e9229a15ec217427f800632f46ba815b0022110c28e83b50bd61e4401d864f0c92359c2e7880319ea412418882e504fe35ec363966d2d1233649de8cf084ff147400185c10b864de468483df1a4604849b08b3f1a823364678827f1361200e0018c2b0a3a1bbc37c8c8d042e14cc9ff8ca10c5718ac00a8d250b21173e00880031ace0fb46b783fd0caa35d42218c73100627644a285cf18a2357c61649d9800631cc65e8ca12a92187c6284803800635d40088443191a085c4ec45eb876a168432b85c30b82189c001801107fa19544018419177632fc6b8848717462e745cf8ba10e0619a438d86830bd6220440587a111321d7c1ee8ffa9007004432b85c30b82189c5dd8cbf1aee35c46b4840102b6121c1f6850b2055100600883fd26ca000c32a85c3197e35c46b4851d090e0fb45cf8b990802107c3fb884d1a510ed600183b5185616a400185850b6e331c2778b02876b0ed400185b7198e13cc622864f0c92200c4fd86c52c024d124fdcc0f15f63682401c64f0c92200c3628ccb2689200e00188030b6d0ed600185b71856331c2738c850dde1be44fd85910a1614cc7eb864f0c92200c362886d2cda004401d8cc11af235fc9a2851d076a2cfc9b349fb800616dc66384ef002a55246608c5518ee187c6524803981e2eca32bc5c30b82189c0018bbb1af516a60018d7c8317014402a89790b51000e001897900aa014403a85970b2616540c585a994aa16a44e38abd162116a652a897900aa01442e085c313f62834509860b162113ae012952e894703d422d8aa285f3182c4b7412184da492a054d39f1a5a33fa001c5950152128c32780030b5200442e086490b86048462b86c31afe35cc61893810912342a090c0a90c9e000c2d485ab0c924a8c68790a50b86170417c40a9837e000c2d4864f0c92070c05485c10b8e530c37d830d18ae1b0c6f084ea8153000c2d481c30b56343a001c5991006000c0d481c115ea15bc05486fb2cda0c1c32b40a982d242dc0908b670151200e00181c115ea308c40193612739200e324864f0d8e00441fe85c11e3a200c1ee8d169847192432785c10b86189c2cb86c893bb330c4ee8cc4800715bc2b68af518ce30cc611801107fa1bec00183092cda32ec631914b1629000e2b78af518ce30cc0e280151846000c2cb864f0c9233763618cc7977656da001c5c10b864de49a682e5000636046a24c238df617042e38cc7061208ac65d8c22998f19243278cdd0d8e3f9c6638d1699bb1bec2e085c723d20c349a64c6798ce2bd42cb966d1fae3372633caf50b2e319a5ddc5c10b864e3c5dd4c678c9e170432485c30d92319c17cc62705f2361257ac56f038606fc2cb8c330df617042e38af529860c346a44af58c9e170432485c30d92189c57a8cfa9a8b33046e38c7699bb5a2466e4d17894600441fe85c10b86452c7fa8d451a172eb45d74cfb99f62eee2e085c3177533ee2e185c10c9e192436486271b6a342a66ec0111ae630c466e89da999709a49254c678c9e170432485c30d92189c9a24c238df60c24251801107fa33ec6338ccb1846452c70d8d169feb004466585cb1a89352665d8d489a1f343c6604fd1802a2c0a6c2c01107fa17047e8486dad1221b217cc6ef0df21bd42e086e904ca0be46c24d0f9fea343a696d39f07ba34b27fac3dd1a913fce29681449fcf00441fe86490b8e09948ee4cab8a3a32e40708caa996307c491e4c9985f6580a32bc6570df60e048248cbb13aa00441fe8cb12296308ca1b8c9899eb4c947964cdd99ba091c67a4cc78df60c3465dd22114c131ee65d967d049e331a4eac9d518f53126026804718913f8e2e085c723d13f7e0088441088635b27ebd377272533de1338306997759f467b4c7b9976054463d4cc3849e09246614fd1a44659d456d4fcb84c20ce27e4c1f1230d39f634c8e7c9f8f5314949929c9f870abcab84fbf8d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c67e8d9d2ba2325446644d397fe4c8c46688792c96160c5e24207831615bc5f6811d031615bc2b685570afe2fc43428ba318962f4a0c5c18b040e158c5ec42078316158c2ab86f9040e062c08e85630ada155c0c2857f21222f741c28aeb116e3f942699641174d134e2bf9091070a2bac45b8fe50dea1a1467984d30b0659045e04419ac822f2a103c18b0ac6155c5ee8b51264623243d0889b15b1062e2b6841903162fbc5d0866f0f322e0a0c5c4190ada155c38482070832155c0c54619908e509a242c57f22062f5220cc485023a15b42ab81850afe42441c291d308322f443b188b710ce43fc5d04419890a04742b6818521220e142bf85570832486460a88b71fca57cc2c1820717291066242811d057a15b40c29091038607041c2945f0b2e16542c184190c32181c4398f4118123392242c4850ada155c5f7870316aa23fc5d04419974a2efc5978687083112162b685570f12081c2428b468f131c0c5ac834726fe2b8a0c5cb8713d627bc0c546ff9e8e22da37cc9cd1392062c5be411d823a158c540411d8df21bfc2b78aa50ada15bc2ab811c8e7b0e6c4c146ff8df215b437f470996d626744d0818a8dff15f437dca6522b229fa37cc56f0ac61be454a86f90ac62a4c37d85570e0644ccb0246fb8df2158c54b46f98ada2a2c532856f0df22a22242c3af09091be61038a868deb0abcab646ef855e2b2a374cb6b25be2d1a36cd0d912851b361578bfe8d5f0ce40b98cea8007000c708465d80063c5a32bc0031b2919560018e2c8c9f000c745464980061aba13dc00304f5009e00180268c57000c682409b8006026a313c0030e11131600184c485bb000c16e40a78006029a2f5c00328e9173e001897e8227000c08942f380060bca180c0030601172e00191ca8b8f000c96245c5800647fa2e1c00312e917060018fe08b53000c822455d800640a228bc0030a2d14ce001865c8a3b000c37f44eb87625712267c3ed084912ce001931488e7000c34d864d0cb611ca24dc64d0ca61b0a242c7032bf511ce7df84ce88c3214426e4195a65a065221ac71b06a6184439e4427955210d454b44019692040c5b7411d94e2119c2c0857d14fa100408e8a8e85a321fc38d8426823b42ec168886b023a2a8221aca7322b22a42217cb551c562e0a213c6832bed108638c873c8833134c71e440194fa134c538423ba08208ea1dbc3871ea50ed634983b6863b0eb48ea430b8f1e3d2216cc0ab1dd90a7e1c38de884ff0e2462e423f82b639ca10bc70305b1081e2ac906511721b3c23386d91182151a002c4410009079e38f831c8173126c05c418b87160a7a00ac153090900462298922800700542cf818b047e000c1038217002a004413f81e6840f181c00a81ff0df617042e185c7036206dc5dd968d2986257485b8c631652182c5934003847e085c00a81fd0022000c1038c2f091a2992103c23f0022000c00a967b0362081c24385a31ae1000e001823f042e30ac00a81fd0b82170c37486271e9a2c0a13fc48d185216d46184207842e1bbc37c86fb0b82170c5cf8b9d17461c6c3828c0d162a257c3d9833f16d6081c39e423f802a16942d44217802a000c00883fd0caa16d42778cc683ab172c50440a988421e7200ac0150152166c0c5c97900aa014452a89c727162c42054c01512f2193c32480a90d861674001801107fa19544bc80551836014411f8053007629544e382170316121c5e48d6d1ac62744644418b80aa01444bc8a55138e079c58840a9802a000c00883fd0caa062c028823f12f201540298045007602a40ea830b090e2f2465c8c89029a3b4a0eac04f00aa3494001801107fa19544bc8d7118a6121c568899a802b000c00a87890b42005400187890b3a000c00883fd0caa00543c4878f03aa170c2e086e91e9a189c3aa8657177632fc6bb8d7102b6121c4d0855d17422e743828353244d005613f859b00290c2e2e185c1175a2ebc3058bb084ff09fc3278649002a167466e427f802a193c2e086490b86315ca0d86268153000c2ce8d7c802b0ed42d0827f076a17ac3c881d5000600441fe8655002a10bc04384530152100420c800300220ff432a830b03ce30a424381bd168a34e421383d1020a14b43e28d50884f14747ef801100762754a148c888617000c00883fd0caa17042e18d71090e2e8c5ce8b9f0e321c0c334868b24660f4436640a98c92193c001842f08a61b1c00883fd0caa0c2c0548401997e32e424381e68617000c21780830616021c2e185c50a5a10d49e28583084e13ac0e3430ba75e5522054c51d000600441fe86550152079c2438c8927ea31ba0f3c5c10b864d52054c51d18ea4fd46474015800600441fe865504fe0ed42f587910d42193c2e08649002a02a4363966d03ce32fc65c934b090e2e720f3c01107fa0ed42f586a10f2209fc001801501521184324864f0d8e195461581e719ea5a2423986ef0df60c2c7e49187066a07bc51780ed2c01079e4368fdf0dde1be44ea853308021474008803b07fa07e476987e9168a214408bc48709bd02a67ef80110b82170c9bc8cab03ce32ac3038fdf0966056c08b80a90607142c87740a99f92461c05481ef06061bd2259cd0707ba0f7c69e81211a41045e4ea8fdf022d0c2e0018c2b0c55045e0ea8719190e32ac008803b03f2509c3f287f7120a) (ReplayFast.packedGroup 6 0x3d840f48f5f090e324c6d280eb28620fd430b840683d34e948cb8df507ea50f20cdc19b033a38ba0cdc5991ed6168c7b281e91bea052c07d819a83d3168c7b2819f03a63694255819d05ee38bc0a580fb03d23d8421d831903463daa18cc48b09b2564408d41e9833e074c26581e91ebe11342d181a30942501a189c59f1ecd07a60ce8e2f01f6052c2d18f6503d2067c6d28d350b323daa0f4c4ab03a637d42cc8f6b0337042c93c94448217067c6d240019d7200042cd810b1ece3d7c0cd800f13f23d84717850f084d000600085b6821700ec75c814d00923dac2cd8f670886042c6fa80d127ea07e487794271c5e1f94287824513d63d846d28055089e03bc0d290391d260d147a2410b8b363d9c75c948d098e3a4c297935f1b49000675c814d1ed63d945b487e30fca1f5487487cb00023a4c0858df5288a36940d281ab1c5e3d3c07d899f270e4e2417282ed06223d1477f817106b5042e0a68f6b16d21fa442887e51066037c0f489d50216499c6d2848b0016137c28580190b2215042ad410b93aa07a40a68f6b16d21fa442880df09561364245875c80033ae40a68f6b1eca037c0ba8979277200046d285450a860c4c6fa810b26e50c4e06f93ff27721cac28580ff029a2da43f287f70fc61f7c3e185351a2234349ee809324923d8428881790d2a09d42558451232e10b442c8855059a3d7c1f5888b1142121c22085cd0805042e188812703e63d64189831902e23c7c12f836280033ae40a68f6b0b363d945b487e30fbe3a4c06f93b912f236943f48049024e1d0c000810b1bea275485482450a4a160c2ba858102062a5a292c31124ce07cc9fc8312833715fc2bd85730a16344c2d18eb902b61c24031844b087a27340fc8f6d1ec239ac3f1805507de14ac292842727fe1f54a4784c3092a38bc749812f1e3e029c0838311062a066c7a287b31c311c262d18eb90e1236949338df501a243ba384c5a30e123ae24fcc9f91b4a0694749800f1ec210f44fdc50f124927e60ad80d70a5e07e474987e3291a1f0c6fa93fb0956465c7b0843d13bb143c877452f9ed6056c06b81f90fca27ac7af87cb0fc61f5401a9487286e38bc23f852f1cd603fc9ff927b0a16003c7b0452f9a2633d4082815f139a27e4293852f13b927e60af810502b607e43f38fc902823d640f7820f1bea509c14e8f1f1bde3d14a348d4f24a23db24f5c44312092776327812493b33d3c17282ed1d9a3bfa4ebc47f091249447af49d5888e10ec2208f671ec23d7c266851b232d274606f80d701a23d946d294351be92736221843d1ebe3d841f792729393344c0ad8159029a054c7b38f451cd638bc373d1d7020a461c19583210dce146428e461780e202140438eb6880f052c07d8c35023609143e789e71be620dc7b68f5f0c2e101a4d0cef715863bdc6ee487784e20aa443b499d8cee1e34af64027a092009c0e3497f81da4c024bcc48b286d25d607f8967812605e24aecf0519450dd615a8374929737ac18a8dd28b8f171c3dc49458aee3c9400bc57d002d0d56423835507c5207e38c94d92362591a144c6711182532414446dd9ed2263a1f2c48107c91b461c582750dba1b4436a8959103d1a0e33382b50333201443c8198896f034406f84b687ff1a0c1ff46a98d5223fca8594f31739248ea798ada8bc317841bf48ff8d522e84401c56f073e0bc2354cb6b0d52200c056856f1e9a2e82354cb6b07622e643919063119a2324468880510f2206c3d386a913420f9456246a997321c8c1d88641a0c6233443c8c3715890f963428667071209cc13f82b52366252c1f086a907ca094422481590c81200e58a8b99070e1c8c21541478e06275a087c147021e200a47bc8c30f4e22fc4028289195a0f82460c6710ebd22e639a93e28d0f1a1c841489b9632120459c487f8e0e0d3c39f41999296084c0cc486b87ea036c3aed3731b491bfe270864d0ada54e485780bb206e160c4b346fba0861384a03442782a249ba0c5c86b0316476c2b1856d0b02155c37d8a5b14d229dc1c58ccf0cde1bfa0c5c5570ada158c213839710fe0ec48fa88c90f42062c83291ab1731062e381818b0eb921fe43f8aee884f158c2b687550aae483c45b8fe5214e109a43fcbd522b22e92439d187038921ae2c9886a8f131bb419a420790d61e24103486d815a539a435c2070afa158c2b685850df62a02401d1d7261e0c223cec4292986548c18347898ade1d8e2c28a8889a70e5c51144858b0a2a02164c62d0d85081e2b7820717e2081c2b78a89040e15bc5ab83af0e4a158c5ed856d1746119c08e82c9015a368c84b839b05aa2b8413782770ce6223c9188fef17d2562c2dc8be28593081c2b78b570ac62f6c2ab8b2d05920d046d1835d030a085c2cb85831d363e4c5de86912c8a396c23b844b1249081e10387030ada2e9433785570eba134c45b8867090a2a2a384c0d721dd1be607a90df18be0aea269c2070ac62d7c381834726fe2bba103c3b1040e15b42ab84d3168e1b5c55d44d38e061c6434988ff2b8a2b12103c5570ada158c38183b123fa062e338866f158d047608e85850ac615b42b7818b09a6081c6018b8917fe2eac2408aec8d9b2ea4b228b9689a7062c2b1856f227204742b68185040e300c5ff8bab0d0a134c5ae94ff0afe0eec848826f0d9a2fcc0e182bd0762)) (q (ReplayFast.packedGroup 6 0x15470280531bd601c4039820f048e081435d821f121a42a46c385c91c0e10e4a3f8e02813f0b940288dd3029a04b46fd80551c0a014c6f5802300ea0bf46f281af013e361c14286bb13621fc421c87bb1c06508c05b409f835e014c6f5812d1bf60bf46f28247007201446e9814d00aa3814011820f0366381ca16809e836710eca13409f813e380a0d7c0dd1b7a0002096c05300a2374c4a581d3036604b40d78dc4825b078409641ada1f604ba096cd87006a074c02a8e0500e2008c0398075025a377c16c81ad087e10e421d8e0d1c06381c2079277282211fc6f285c9126206ea0d6c1d300a601446f58dd3029e06b407f83db1baa069c6fe412d9b0e074c0298051129637ac1258dd3029e083c0ce8dd501fe04b43ea85a30b3e381c7048447255507860d881bd03c2377a0d9c02100e60b940d981e3844a37920f0c3db1bf906ce0e980511ba60bac1738dc51bfa06cc0de81a71bbe17e49ff8dd483a701446e980551c0a143c704850b2bf1070eb018dc48377014c6f580511ba601bc039894b03763714b0182e527621fc43dd8c7f03830b0c00041bb85d606be90d8c24835b092c18a8c1883470bb44cf419b809645b20bcc16b230e475c0829049207614643274145a53e339a0a0c315023b0534927410b840608f204fc04d007610e4a13400587625602000c0011cd6027c08e8f6702ae38bc082815d1e8a056c75c810b0292001409281fd0366420417a944f1e9e0df4485411d813e00047358d130b3e3ae40ac81531e8a38bc082811d013e167c75c81591e8a000473581531c5e04146b0904905f63bba085c14102163ae20a0c0011cd6027c0f289c8823b148c08cc5190601042e04f80011cd60674717815727a63d9a04fc0011cd6027c7b3810b27a63a4a085c09f1ece166c002810b1d72027c7b38f6b000239ac7b280df12f22da428f8da50fca1fa43fb8851023212ac08e81f103de3d646fa8d5527ee465c14e802f07d63d7c78f848706d211042018a0309be18547b6411d895605940a09267005a4fdc6aa4119800a042c75c8f6b1eca2da43f187c312f2369406f80011cd649246fa81ef26e5042e189809f800239ac04f8e2f0216067474980051ed631842d1850b1eca111c0d8853b1b4a217424582f72899042e29a8005000239ac75c85b713a2273418180011cd6027c7178cf502be04148c387c503de3d646fa829d1e3e0ca403b410988ba33aa04fc535000a0004735810902c6042c75c85b713a227349d390ef01fa027a085c0011cd604240b180371a26168c0ed86271eca111c0858e93290e03f49db87cb0a164c740a2802b06523c7c025886b0f622d841238f6d12e23bfa085c5a31eca000473581db02123464085857b02f104267a28109290e3a4c08e811882f3074c1fa411d823e0ba40d08f4e8217000473587670a1607440b0810d000a3dac2d194510af63d940e98d55155e122c085411982123d1400280370a6a00047358eb90b6e531c4e889cd023e001c1a894268213000473587cb0fca042475c89d103f104267a281091b4a1ce47b687cf0fe60004735816101d6046408e845d163e33ac12282671e3e3bfc02582eb276236bc2e48f5f092e104208ec119000239ac0b08f45021236943e988650e723db43e78851006e344c7b2844703b614ec2858767263a0514749802d023a083c8548d891a9e0cbc48e83310b5104760008e6b03b600147b59267286206dc2558f611e9e13640268d991e2211fc7af93e11a9d04660848da5000239ac2d18f6507ea076c9b941098f961f94084811d01ae046208ec1f90233168c75c41098fa621943e787bd0a6a00147b580011cd63d942db84470916058429d8c93013f142c77c40058ade001475c85ad0b56068c0fe81b9036a06ec7b38da51c5e0bdc0ab8e9301fa3d3c6d2809f0f9a55944c982e51e8a291c95b89d8813f1eec3f0895c800b07dc00289c902123a4c0d681af1b4a035c0fc87e521d2027c6fa808f288602bc3b4811d0b2a3d944eb86ca813f00140848e93000239ac04f9237240615ec0654109800a28ac0ba80050ade00047358051021238bc3d481c1020a057c8eb918720923d3c81d82d3143e242a084c56d023200144e4856f021240d208cc0d701a2369491f8df4821303f40fc87e30fbe04246d281c3247e3d3c6fa838d12cd04260fc87e30fbe03f4172811902ea07dc055809102f20712002c56f000239ac00281e11d26066c717815301fa078c0e18da501ae04220bcc17906ce0e8a0f1c0011cd600140f68eee83370004735800503da07047774005800a3a4c0cd81e9037e07042c984d11b4a07dc7b3811d02b65614365943713ae1da20cdc00503ee3952002c0011cd606bc0f18eee80030014000819b03d316547b2419b8336001400081bf1b4a066c0028eb901be05340fc87e30fca1f5487481e9280a02c47af847f280e3d8400280010352164c7498edb1ecd07a60028001012206a4749419b800a3ae471780fb01be4e9a002c5990b46066c7b5859f1ece0c6471780051eca111c4928e92800b3d9422381511d26142c2878f610362369417b8091091602c43db87c10f86214c0f484d909be3d7c2558c83000a0faca688f6c868b0224122842d07d6367a18cc19b1d263dac0a580ff0b463d9408d87c90f9e1f0c3de859f1ece111c91c850b0a1e) (ReplayFast.packedGroup 6 0x21d446688790e4218341b49647186e24221b4d0bf119a21e42cb89e910f6152c1578ffa86b719ec38795068667263c488431985860bb485f88c90f42263c48b42ed85da27c43c7858512010bb616182ed0b4a0c643c285810b0a15f403985e700ea18bc4f2870300aa183447988e7083e0b4477083d51f5d0c663aa879505db1e444f842c385860bb43c889f10f260154029831905ce177c303833313822584381908d245252d2199c58311dd0c664dd8a170aea15ec85a8703140227dc8a789a885db0b0c2cb805500a6013c039807505da582418c89c30aea15ec235869f140e27fc4d794ab0c0218c48ac897b144223ac96f899886330c6400f801d0042008c19989bd0b0623f2199c7190b2e0154029804f2bea232c43a833308d6270433f946f127e591c30386132a9e180c4dc89610dca063c1c29254866757d446688790b2e008403983331382266c33295210c0e184c4dc887b11490cceafa88cd10f20154029857b0d3e180430383330d5226b2199c665055e1a9a18cd60921390bb62cb8055009e26ec509858111c2286c38c95f5119621d4176909d142d0bb618c833b2c8e2532161c2ed0586277a18dc703218e248218cc02100e61e4c5098613141219ec387887b2a0d0b0e2d2859d0b2e015402996090586181c18c879305ce1a5c30e86050de60c6c38b89f10e061a448388e5b119623241a783470f4225b449b91310cd20e14659431b944225dc5088691068e399218cc5970b3a1694161960900e201bc02a805300e601d43ca863110f623ac1b282c5063652ac18c431b809e169403780730b2e1674b048795058601d431882c51be2063c1c2807110f60d94475860700aa014c02886810be20c64188833306720f240f582c706360d3c383803d1cb64ee457c8e8e8637256c1da893a86334a6c1e28e2106320d3c1a3893686330154027831885875824038806f00aa014c02780732a9e180c30085df06c60b0c37286470f2a1dcc1cf929b078a388475a8ddb1d961ce418ccf7b095e37da189c779112a30da181c70313d10bb602a805305da1e444ef82e70bbe1a5c30386050e2e27c43488777119621d44b28347296a1b5423b42f780e20154027805100e60b941a783651ce239bc2578dcc85db0bb44f242f580aa013c0288e831ba212bc73f42ed80de0154027805100e6245c16282b51ab639a2173c05500a61a5ca5541c18d4201bc03982af03810b760e58a7b039d0b6630e9544852303bc05e4289a8de2c22142c537284d0a0e48e851c847b1d342b885690bd6138c81b8472844b0e7c37142058d0a199c15a82730ef20e2413f88951e95080e15a81e9857a00020f1d51d078d078639b8a1905b9074e51c8b81144a29741a7962e838709c434141bb8b8e148c8e241b39ffe1d7a0d7c68507560f9483b41a3854e09c41444181854e23da096c10d237904662ed892b0cad02d60828143294e046204fc09f1bfa04b46fd80b51932371205ac0511ba604b46fd807100e602d4188812905ca0d9205ac12d1bf601c40398362813f068c1c581a3072e060404f8ddf016a06c46e2819f00aa38140288dd300e201bc03980751bae243c23f917111a60aec7018001055e36e47dc89268347027c6ef80b5036237140288dd3030206e4840819f00aa3814038806f00e601d46eb847f11a6380c6dc81a3132e45c415d8fb915ee00020d1c389013e377c05a8181037242044974181813e377c05a81b11b8a014c6f580511ba6008403981a30302078a0d1c09f1bbe02d40d88dc5070a04b46fd807100de008403980751d9a375c6f2906d05da0e5c4ab40b58346580c6c3809f1bbe068c0da8e0b016a380c246819d1baa3a940968dfb00a637ac17282fd0522379205ac09f1bbe068c0ce8dd51d4a361c0968dfb00a637ac0118075035e0b9417e8de5081e0a1423f80b4835f580c0d1cd87070a04b46fd80551c0a014c6f580511ba601c40108dc5035e37940d181b31da252248088e0d0bd20d6caa7894d072a285a0d9c02300ea104c6e280511ba60b944cf87cf110e014c6f581af1bca052c04f8ddf00aa3814039820f0b92176c706824d0bd210fc64d861b00021a84b2441a380a2374c0298deb1b0e06bc6f2809f1bbe0154702806f004201cc701843907da068c17280ad133e06cc3e78283106e089c00085c908060b142448ca72bca421470341a380a2374c0298deb035e37940d18ed0836701547028e03087201446e98d87025a267c3e487cf107a1ef441b89a10b6238242878fc7099e0c6c2b341af850a06020d1ce0300a2374c0a580fb00aa381405bc5c91aba046a04fc02100e6027c0f1809f00a2374c0a680551c0a014c6f5807100e600e412380b71c0606bcb018dc503461f3c6dc890d1c0d06be0298deb013e01446e98d87050a06040e140b780a637ac123803900a2374c0a680551c0a083c21c80b71b0e17e41428ffd0f56060424690e91b8a382c9b881a91ba902de05b8dc5013e580a05bc0511ba60154702807100de01cc03a8dd708fe234a04fc0551c0a01446e9807100de01cc03a809f1b8a02dc2fc8ed71b72375c23f88d31c0502de17280511ba6027c6e2899f0f9e20dc01b814d00aa38140298deb0046060c70680b71bca49dc70181af0b92159a0d7c02100e6089a05bc2e500a2374c04f8dc5133e1f3c3f98037029a))) (q (q (ReplayFast.packedGroup 6 0x664f880190b0a15f401084ef09ce008c2bb96091202239c47d88f511b6239447987450d1a16ec13886730ab21e8a029c5591345008e2c09609004601d4010806f09ee444438080530dca01cc038961f06ca0144376833913be245c4f292f912c9008e2bb96232c121d3c010806f003a008c039807509ce13bc34c867708fa14cc31682bb2c9900f602a80511dbd008601e8021013f07040378073058a249c15380008033582403980750c5e00642c281ad0afa0b0c47d860d013d006600c81ad8b0a23f200cc57d0031027e02a805300a23f4c79a850f1b9d013e1578000808b0aa40004021807a0114010823f00aa013c0d683b11385008602280210d4200f402a8023009e01d404f8fb31f6210ec14d8e45053211fc0ea840f1f590a6e14d82e5004200f47d980551f6210ec027809f01aa014473d80450d42267c23087ce8537008401e8fb3008a580c72280551f6210ec027809f01aa1a8486480511cf61f34a29429981aa136c425884d0f8643a492494431d3e06946d941d5890e12247db81bf1b6506b6470869b1b7a1b22022c021007a0b9c027809f00aa0a747d984af1f61008601e807300ea0a640d6804505da58240ea89c10cee327c010862c83ab0a640d6804505da00f40ea89012b720a6c4bb42ed944207544e142e7809e027c02a80531e6212bc799404585320b9c038806f00e601d44818299035a0b9c0ef81eb0afe013c01e89c300aa462476b870311b21d14029805113fe1c742bc8a0722b213ec4d791670a6a01146b58e811e623a8428893b9062e2152022c04f007a3b5c04f8053008a0144257841b1d0a3ccc751814d277208c4a1342e7807a08fa14dc04f013e01c402a807306220d8c14d42c38b0a23ca14dc34705d908fe03980752c1236ec73e41ad853200f402a804f216a586c23a829b035a16242c7823e835b42d4038806f00e601d44d78a0722b206b44ff429b809e015425e88e100e601d414d802113e25824316429b9442163c4804299807a0a641d290b5009e0154b0d8475053647d44f489a320ca273a14dc04f00aa12f434d88e100a601cc03a80210c5a1814372918a85330a644d981d5807a19dcaf680211da201d40118413003e01c4092804f013e0154029804500a2075406a84af1aa63a047988fbd1e26052c07d8441048e1ec20eac29b03a90086af6802100464604387857126550756011807508263b447e081d51e290a6e027809f00e20154039807505ce1a5c47883610a7e0bb41ad8fd483ab01547e6804f013e014c03980750c5a3f6418d81d4853300f4027809f074a014c028807300ea0b0c84c88cd11962324442887505ea0bdc14c8a11053612bc7428f33062a25dc173862d0632285a14dc05500a6014414d8b7512ee0b9c50b42998e321e843488747007a013c04f83a500aa014c028807300ea0c0c14c86070c5a21bc173869711e20d6c2578d6b053625b4334833286b7015402980511f9a3a14799850f12d10a663488747009e027c02a80530bbe28242dc866906663f3479984b105310cce027809f00aa014c25784ad1e620a6614c835e86071c0c4428747007a013c04f805500a601cc03a85e70c5a0c64181831b1f9a12b4794805500a600840398d8b044e2b6caa8827d188d0c6e25785e91e650c0e18192328633182c5ba8303895e3f6217bc3a5213223243d088cb10ea1a44027809f00aa0bb41d2807100aa014c38c82f70e06396c30386cb0bbe0a94a918c3d131e0e2c4909173131a0eec47c42f780aa014c5088e4f22e6181c2ef8a1685eb0e9484c88cd110a00f417b82f506060c6217ac03d25e2285c0298051067e0d1c1a7897712ae0b4c5ef82f50e4e27f217bc03d25e20e9484c88c90f420bdc18d43198d22013c04f806f00aa396c176860721be1b2a17bc3a5007a013c04f806f00e60bd415d860700020a5440742f580de01cc15d86ca85db3e342578f8885870e944e091f511921e84199423f91e623948ac88f483c3007401186fd03c106b62c58902807b0c641b482c305da42fc46588750b2e0154027803d0b062384480833b06b500f618c8369035a0bdc2cb802100e600f419f834713d21e4c1d0887b12e6089c63e41ad93821e4c4df403d85860bb485f88cb10ea45cc17288cd110a179c2d2804f00e601d411f889d115a22d43a0841d007a056c29d886310ba1fd43e593b1023e43bc6f88f0f01a206b435e862e835b370c17e8de2807b01c402a804f00e600f41da836302a20c440d6423f85860bb485f88cb10ea45cc172831906d20e3446688850b4a1674038805500a6011402780730c0e1844307823f06c60c441e382f51d560ed40a881290f5a42a46df87fb0fea1f6c17e812f083e17bc25a8ea685eb0114a13814d02b60bd21e3c60705860bb485f88d10f4e2334424868b0b4a014c02783c701be034425c85e91bcd0f1e0278a791b020c4405682e500aa008c03a83e7074a0ed40948dbf05fa0694a5295ff0bc623e21dac05111ba395a11fc055008a013c028803d047e3c3ca13438d91ae1e4c46a42f786d20c6416182ed217e232c43a88cd10921a2c39085a500e20154022804f00e60d6c46b89c112ae1c1c1b28435069e591c17b8feb007a183c0a88901284e15e425b846914090d6e2f3802100e61e4c4a9834f22e60d6c506436986320b0c17690bf1196) (ReplayFast.packedGroup 6 0x13521dac7070e0a2c9a1bfc279031a0dfa1d9c5990b26081a199c6770cba0ccc3644387864631f21bbcb2b0bda2e0a03ac2db0b8a0ce4104807486271cdc32741e98d420abc0f4428980460c4c1bb83870ad619fc1028288870f51bc5584377a97a0d8eaed8abe8627542c157856b0cfe340418994f3164d0c4e1a7831307260ec449a8ada86271c1c1a787190d0a4f2c2a592fb0c262a0cae48b5283870e140e14023863a1a849978ba5028e2e8c0118b6b158a53ccaed8b9d047e2c52011d32f00462e920a3c31d06262c541ca932f174a0ec40a34361a9a616da18ecac506c22dac5d0831d0f221a641b18b9f054e0e241d98b47078229921b0c31d17421e441b18b9f0d1e229c5a38233075a2b14153827111061ca44048b150f4247cc4c78ba2863b2b141b18ba5063a2e7c347872107622e8c83088c90f42263a18ecba507620d8c5cf9087119a41340118b6b0d1e2b1418e8361168d0d8e1b194e1162a576c562401b8d2e13cc00d436397420c4c5d1836306ee23fc5d24377862626745d1436394ca1ccc056858d174a008c5b582d50116425a189ca65062616145d243138e06008c5b5945f260d0b1e342831280470d8c5cf82c717461e64331866900450d8eb3583630c161834011cb9d00462e82163c3ab06ee18f4b3583630c0e1c6421595d124ba2c5446686e1058e02b435483a109fe47ec1ad8b93103a26ac2ab865f0ee50dde1c48ac486c70eac1b18023173a0ddcaf08ba286ef21d438c83ab2c8e2c541b18023173a1dd41b386e905a653341b8c3a119650d8e38c86411741008e1d583630e0202b43878b1517460e1c011436386ce1dd41b88b9f06c625521b8c3ab0d16421c1b88ba309e22b121b8c8c9103633549e88b1486c71cd43744361ab922992081c10315750d6e2428bdd05de2f6c56c83611a9a2df2177c48517ba0d6c1d08b2506c22df41d58ad90e320d3c4068707103e0bbcb198bd686b72b641ad8bdb06c60dc45ee837717b21e3477d437786b62f6c1b88bdd06c6063c5eb9511164a1e3ca5b437186b62f6c1b1836116fa0eac1b88bd9090201445cd437186c60d6c5ed818f17ae0d845be86770ee620340568b2486c712145ee836116fa155c34987190ec215bc5ed436186c60ddc40a8361090a2f721b0c3b10eea0da45928377069e0d821b4c37116a20da45ee83b906ee0d1c65a836086e30d8c1b8437797b60ddc56c438d9f7205b4b26437786c60a9c1cb898f11861e9c7b18b5106e3426c5404369ab4a2a021b1c39f06b62f6a1b0cbdd17b2542c49a8bd686b71214381836106b62d441a3937f15b10d6e5ee8a8106b6426c5be4361890a2f743aa836306c22df21b1ca81090a2f741cd8b2506c62b62168c6630e06584420f888110160b443d0889922520f647fd42ef85960eac1c3864305dd0d9636a86cf07124b8a1b1cff9116e3f942bf841886c32f6c1adcd4d15b104be0a690ed025d0d2e329864d066703a42e0431b82ca0b2211fc39d10b6557480842038c0e08fa013c6a10405006600c8026832b00640ca43198032128a0b6c01902d90c5e00c84a4860700641bb42ff80323c0a17bc01914510bd600c960084f7006413d42ed80322b22173c0191d6d02e600c80b885b300645a542c98032274a004c01900110a3600c828c8587006456942a98032141a09dc01902750a6e00c8bea853300641a5423f803212720f0c0191771075600c8b728383006440041ad80322a8a0cbc0191465061e00c854e824b0064856409f80321402045c019143901d600c8a0e80e70064505407180321412037c019207100c600c803080ab006404540538f220e6c00c82d500de014ca3986990e5e02b450f874f0852157490080552a46181464e95aa80df1a64b14405380320b5434c92010cf2014c95b8381047610a43ce865b2a460b641838263057613b499494170d85014e00c805305aa02b433c86990e9e0de40cb853308da015439690210226142202ac74f0d3219e41bc853308da029c16a9201003219e4214952306120c1c083826300620aec276822301060b22029c2d50d32480488690d1241a223499686f1014a160400c879d0852556ca9184330612278c773403d8d3214ca010c5611dc5007e3428552803b05340ad8e86803300644e3857f11dd0066010859b0b42165401e88ef0af2006400e89e900a6273a00ec02109de279401085a10381006601085a30b2a168400c84ef013d006600c802100e2007c00e961f024a0a440e340518cfe0812011c2cb0e3242ca00cc175003223bc2c18187030a15fc011805100aa0eacb2b8a0500e6270202ac9891d622602011c8ef0afe06140c3858300421684011855702ea0064b0f918100aa0ec403789b7131225247fb891a80df18fc037898100e721a43a8406fa41246cc484405593e626144da8947123227d4234869105960e1c2dc866d06e101464c2965713f9008e011857903a9008e0ba801900a223d42c181850afe26dc4c489f307563fa401140518042166c2ca85a102ea0064038806f00e601d40d682ff0ea600f4479857b11ce15243d288cf23ea015402888c5074a0ebc0f088de835b00842ca85a10b0607ac0c2857f003206b400c83ab1f6d07560ba80190322238c1d581d5104623448fa41d5a366236a0d6c9812c8a2612011d1b31235006600c85a10041)) (q (ReplayFast.packedGroup 6 0x92c39c8d43182204f469790490233116463e811904ce176ca0c413d862216fc2dd801119c608d43fc87f700b234ec09bc5bd0b720436221840480230ca468a80591a760044058c7391a8501862de85b9080900461978d2b065234540a7810d027a04dc0cb8d37002214a4699806101aa036c058401180b234ec0868137032e34dc223850b002209841978d2b06523454198832d182216fc2de85bb0b720c4c28e9049123a319466482eb043e1fb441e84251a660f544f380f1195d0436008832f1a560ca468a8331065a016469d8c110b7e16e4086851d0c9e24748248cc918ca0bac10f87f30f9e0f546578767290e325a086c331065a3044375810d00c234cc229891e821b0cc4608810d1a6e037c06a8caf1882075c315410d819a098422e8b1f021232bc09980d701a202c661093731881018602c8d3b087a013400883291a2a004c2df85b900c234bc68d8c7d1992412401c8c650f560bac72f406180b234ec21e804d002616f42dc803b00d62094202401184c20ca468a8331065a304403080b104a209546648cf90412346c6978527002234cc31b822702be04340418623057d04362de85b9032e38fc02a8d37188203b42578c210912347a02cc16500b2043467183291a2a02c412c85192816350a086c0591822092c123824d021a34546648d430e6e1464290832108be1312086c24b049a3454a068d4280b3147c02c8caf062216fc2dd810d19c608d43da87e302ca004c5b494a11a6d016628f83110b7e16ec0868ce3046a1fe4025805918ca00dc2de8767192e03f43cd808d01264b0c620410d821a32bc2d98d46829f0f4c67c413184ba01ca096c5211a6601340098065087e50ba086c32f1a560ca41ea8d14816b037c06e8d3719f2097416440b19822092c12c825119c6350c664832d06620a0a057d275192d01962de85bb0a161484699843f0849016602c8065195e30440fe817880b3016468a81651822091412a824b04b2094467c8ce31a863324164832d0662412408c845f0cae34dc697805519de14640768c410022308416b8d3280cb412402c8d15062216fc2dd80650f6a08d4671832f00cf0f54695406580b231f468a816500261f8c1ef8cf904c60b2402fcb691a6d01660b2801318221b9c194813d2092338c232835705fa012c9d58d2f184e3324a0694a10076091c0fe8d3714ce32ba009c5bf0b7601940098caf02a605640a68c651a2a320402c831106524124671926b00cd01660098caf029a32040a98c6502b234540ad8d3b0292304405a40138026016402e8c8102960674632405d83a204b202cc0591a2a05740aa814f1a7631946358c8080b3325c02c8c65029632040ab8d3b0026304402e80ad03fa06ea02ec01306b90166009805f00ba01640a485bf0b7a06d40d88d3f18420244057810d1902054407f8d3b0f2e1edc058848b0b6234da086d1d7020a31a40eb8d2b188245bc14b8cf8815f06c461080910026017c032814905fa019c66487f10f7602bc140952319f1019e2df85b90219004e02f80650b7e16ec18880131a76055c0a8815d18ca320468a819d020a0ca41958c9719c608d43fc90e900cd043617282fd0219019e60881b5036234fc610809101624fa423f848b1a5e34dc77e83008027019c640814b18ca0c4402f805d00b216fc2de81b5033a06c469f8c97184203fc048879700261edc3ed93e9026234bc2858464878f02441e0c1b118410ee6049838f833a325a086c21f1991019e0fe831100ba016403285bf0b7a16ec1c78c4100ce03e40868105192e319404981550f3634543fc8329046a338a033c31100ce01940a48c110b7e16f42dd931d257e40ec28585191a66193c21288430ff608d41dc438f80ce01940a48c110b7a16ec07282b3263a4afc81d850b0a3234cc327842510861fec1c783b999c60ca468a904902aa31921c7c5bf0b7608d418880c3004a1ee21afc1a317c90d46a13815b029a144a185c70707560d3c49c4195875609cc1c495b28327064c0ca42ef967246045a0423f971a46045c8423d8f2608f20d9c74908d21a1a0d1c5c90a820bbc0d18b87165e1c34334838f05960ea40d941a3965e150411f8bf115c60e6410c870d03450bbe5f8827d00f10a2618586770d8509f613e835f030a0a2211fc28904fa08fc17795a517dd0bbe65a827c851309f465a823f150d09f611f827d10062fbc5438b2b2b922b7c3498b550726573a13ec23f073e09f43c695ef259a0efc40b835d147e56f4515427d96560d3c56f8393073e0af41538f3706ba5724543423f847e09f43c79623004e2b6a11fc27d047e542c56d8be52bb62c9a11fc27d05de1a8411f8adb17ca0a242338351179a1c6415a86670ade51741d289430bf62334303938f10f247ec8508bb686bf485c2cb8cda86a31a14724918502ea155c66d427d8cc20d441af8ae3077202b41ce949f174a184c13e961510762e3a13ec35106be2b8c17783b9073a0b54056949f174a16e42b7945d074a0f0430984670e9209f434486448783184c15a8661100e084c183833f07c220ac43c954d25a10ee6a888b2e86bf1e3c0f443518cc20bbc38c8613055e447435383a51132225c1dc87050d0a19842dc87490512119c1af826f2a0a0d421dcc39d05aa32ca1a8c6850e32184c6488a3f145623b4474821912821744778815d06a2) (ReplayFast.packedGroup 6 0x20943e980091902016463280fb298d018628787c680bf035c02ec1a51841016601d8831002232bc02c8c97002232bc3fb87e5001232040d289c5184101663ea8009190201242df85bd19ce03fc28787971a66023404980911882308426680e3018d010e41288390012320402480130b7616e42288c27048a01ac0708cf91cba06b41318ce31a2a0d0c664402b801232042dd84430882111421c8d3b1a6e350c699816f01e604240b693f119c6345461c8cc8802320943e9800919020044a298c64802320c401d8009190201242df85bd036206746108c97012203fc3cb4009805605840048d2f002216ec0ed8ff3243a1efc699850b1a7610f4267883f00c100ae015804303ca325a021c02b195e00440f78c410c3e33d463240338b5e351a015ccaf001234bc00880130b76475c0158d3b276a4714290850b1a6610e4267883d03921f8c2d3805e805700448eb8c65001234bc009844300c21fdc412885d0fa614ec04e850b2126325a004c01100b2475c0198d37001233e42dd85b900ca058490e91bd00ba221c3f9802b1a86095c22486a30c3500ae012802b005a319460880431a2a0bb412a81552912332202ec059002201948de8025005600b490e816100ba325c8eb8c6518221f3c0618d4300863454176948927863322021c5032476010c1798733282d030e3e780590022019490e805d192e475c6328037001233e40198d3701c2095c09694871a75019602e8c97002201648eb8c65001233e465780650f9e1db41ef82e506ba3452032c05900221efc420801100b232bc0198d37001233e42de85bb1a76111c0328d3307be109468a850b261d01960198d371a76111c3f9885100ba004402c91d718ca002467c80e100ca142c8cb930f0956345426e82550e7205543508d4325023322032cd3b18ca4edc64b405d802201648eb8c65006e002467c80331a6e0384009805d22ee4ed48498caf1a2a34ec2858255088e019c43188610fea243485481550e7234cc0258cc91a86338c104941480b3002467c81db00c900ce019859b1a7500ce22a800919f200cc65780590186034c0b180ae815316f42dd843d0151034e00891d700aa425407781c480cb019465740c3806632bc0048cf900cb07c4032407387de130c24a94150bee083425d853280b3002467c8033195e01640398ce304be02be1ef8d1480e70a5462081ed00cb0f5c6954059848a02140408033195e11540048cf9002216fc2de9095027e475c64b802501f2319402c80371a2a0b644f68d4319c6112c02580c318da31040498796806711540048cf90022004c2df85bd02c22c7c02e80f3048a325c01991bd23ae009407c8c65006e016468a82d913da350c671844b0096030c62080d30126403202cc0250e72350c0848ce3052a030c6204033801233e40ec81d71a560a5c6204009801200cc68a801100b23cb463280651a760c6c6d5824504c6325c0398cc880cb00240198d15002201647968c6500ca33246a386c10e724a046a1406584a205543e8948280b300240198d1508aa019402c8d3a80cb03d40b2831b032e397412282631a86338c0328cc8806709a40194067802614ea02cc0090e7217cc6a1400980b2345400480af00ce142c6578d371a76111c06f801119ea34ec0098c65006e14ec91c885d10c2001c3e590a9069a047a033c0671882011c0088f2d18ca00dc0048caf1a6e02bc69d844701be016468a80132562004ca3487af1a8609441258cc9012f346c6714067824a30840048caf00b2345404b898b00cd04960088f2d001234dc0558125188204c484981c482633cb46704125995e00447968c6510be12ac25791971a6502be0b28457283d01ce1c881548013016468a8011015e34ec22b800900e604c46a18e3304c6338c6648065238a07640eb813d1a55019601c85bb0b7201940968343108502be078816100b23454057805504d602c2057c4590161016600881632a4500460088ce3026e058c1928d2b015e34bc02c8245049a09246a18cf9024a039c09ec29d1881016609e8c65006e02bc697813702c60044671804b00b234ec18880130b7e16f42dd82350ffa1ed43fd8845029e09940ab8cf9006634dc22392ab0f5a308406680df01aa37cc6578c411a66075c93384ab084500ce22a80f50065055e09b814f04ca0c442df85bb0022338c11a87b5027a319401b80af1a5e0c94695804b00b234ec00994a31a6e115458f83d7195d053e18885bf0b76004467182350ff21fbc0578d2f026e058c02c8d3b0b723324525814f088e112c69b8d43032e09b467c8db905023082006c7ef21d216e4a3d9407184211fc006414f862216fc2dd801119c608d43fc87ef0b7233245258137064204f418687fd10e21fec6328037015e34bc0b1804b00261eb406682d91a86186c15b958f19f104f609b801119c60c442df85bb0b72041482492a705ca3324123926c815f04dc0088ce3015e3194082813d048e4a9c66440af80b234ec2218137064a34ac0088ce30622004c2df85bb00c220e441287fb0fa608d4124829d19f23104073949b015d04de0088ce300b234ec18885bf0b76345412582350ff21fdc0a781371a5d053e68a801119c6092c18885bf0b7608d43fc87ef029e31940aa8cc91d92016469d873919da350a0aac5bf0b720bac10f414f80b234ec68a801119c6)))) (q (q (q (ReplayFast.packedGroup 6 0x27400a94ef19623e7c04b8fa300b637f414b829d1e9e3cac1348329262637ba02dc4cd03de499c4394015812e3e8c04e8ecf011a3ddc0ac80a91f4e01ac05784cd03de4e940629267230e3e847d28db1002a016c4ed40af812e3e8c0548fa700d63b3c04e808d041e00547e48a988153025c7d1809d1c01025e0578f7701524f4c74e80971c863b3c0a98165011a40d40fc912f0fc61f9c3e18d310b363eac7d2845f04ce4f7402a83df1bfa039c7a740af81524f4c74e80971c863b3c0a9803702ca027404681f90fc61fa43e1859b281a3e947d593dd121a060c12b8dfd048a3cac7a78cef0652525a04bc09d020a3f244578f9f1bfa241c6f780968153027405491871f923cb40f78f9f1bfa0a747958329120d02a67d3843d1d9e013404e808d1c860054a778c091d39005672180151f4d01967bb825100c9005676780371eee0f7c7a7815b015242a43e7801481533ddc12582511e563c3410493db153101960328f0c813b147c7d3852d1f4610f4767850b011a43ba04cc29d1bf9025e14e8f2a811b037c06b80d11f4a36c4a1a8dfc80e70c4c824406b888e010c034d2731f49019e07f804901be4ab2032cf77049609647958d1b1f550186026820f274a3e8a02fc0db019e3e946fe805983ba3cea021c43d08863e8c1f78fa080731c5493a402b82ce0152009c35b0ab22fa2008c2670bb651dc93b400d8ca6026a004c0591a7600246408061001a109c632400d80b2010c0088d2f0012320469d8061002630840068d3f092634cc21e802b036a211465787dd19ce017a009c061008600446978009190251ec0d881a51a6632bc64b843d028a00aa006c5570086004469780ab001a332401c8265002500e62ab80ab001a332401c80111a5e00246408c110b7e16ec68a80650e72350c93b85db005e0fcc1f78099045225c4699851d023210f4015836f1086338c3fd955680cb0044697802d24ee02c201cc043002234bc12280131a2a096412580971a85004e0b492a7020e50240e5400d802234bc0218455001a093c1288cf91a2a03d417a400d80860024640800d1a86112c39c8d1500261fa46a385b5138a32ba009c039002234bc02184550012320402480132152326c06682f519f1003601c8043002234bc0048c81009216fc2de85bb001a34540328caf01e6059c0ce8ef5192e338c07f80910f3e30e2032c0610072010c0088d2f0012320402480131822035c054812f1a660c4418a807319c500360308039002234bc021845500123204024801302d205b41618197195e033467c80a903f234cc00687e480c3142c02180111a5e0024640850f001e34ca01cc0111a5e010c01b8c650072332401a8c2100c234ec077849708aa272c928806f1a861ce468a406181de11540b589cb00a90176a0e93fe8087010c69d80598b3a351a021c043195e34dc02e8c650012320402c80ff071d016669b8043195e0174632806118820164032819d078e325a032c009190201242df85bd007e1f5c033879a80c334dc0218caf00ba3194032806100cf00d41e0406181aa004469780091902012400985bf0b7a1e6c03087d7095612bc0958d330a16465a032c05d0772319202ec0111a5e00246408049006e03ec02e850b0a1e01646998c41232e03542558061011e024c610819f192d01862df85bd22c501760048c81088e227c3ee886500cd010e69b80df0086319400493f5190101660088d2f00123204285850f274a34ca021cd3701be111c0088d2f0012320400981f90fc620f40158d33280e11fc95c84ab232e142c9ff800b00ba325a015c5bd0b76143c2124011805634ec2dc85bd00220432019d27b253e0182015c0331a6e01940048c810056319407d80110b7a16e49d38063080900ce00885bd0b723aca015c0110b7a16e40158d43088a100c0198058805705ac0218d37032e33e40158d1507be01962d88cae80bf06a464b402b808634dc2de85b9002200ac201816b051a169c0778d3f091a3082021c5b90b7a004401580430805016669b80438912121c61081bf1a7d00ae0b585bf0b7201a422084391a6e34cc0cb8cf9008632bc01580f30ff24fc43f78cc9043a0a041e0404382d6065c67c804318823474057404382d6065c67c845f008633ac02c40438086016614a8ce2808717dc03284e90861004641c8831104a1fec3e187d3002210dc03484430882111421c8d3b1a6e350c699804319f20164632805f01d203bc6208c2127f60a542558ce300cb523c0178a0280b31f5402c405f801232042df85bb02d60b0c6758d152aae338a02cc00919024e1c4cf831105ca0d0470a8d14808700442228d43088234dc2218d3b104a1f4c0048c810026065c0b5928518c900460088caf10621f540048c8100b234ec0328c6502d6010c06e80df016a017c67c8d3719c6325c18c81411a29010e0328c650076209402c8d3b00123204024801300d609140218cf904aa093c68a8cc905fa414a021c009190201240098825007601ac12280591a760194632816b002232bc41887d5107a1fdc2de85bb059234dc0218c4101ce33bc613845f1a66350c2118b6104a612ac6718cc92916455c64b83110239010e02c8d3b00ca31940b5882f0f7620c441e803b011a34cc02180ed18263082046c5bd0b7612bc2114065904a1f4c0048c8100264a1202cc011195e) (ReplayFast.packedGroup 6 0x16c42d384ef212e06140e5864d0ca61952066c26918bd03160c282d5060e03144bf8c3b00d2072a062c1fd1b41030e07a930081670d5c1ac8054811f184c6c14047888e0a9c047803501aa011c0598dff240d01ce25480728183189443640b783420e0a05ac67f0abe11bc178959d0f2606ac77140b18b4a1822057cc010346302a054c185039502762ac835a812f0fe400040919b462fc201ec74f0079023633b8815044a2c142b79181011a2c62013cb1b004e2ab2046c3850f2642041d5808d162e15e451d408d8f2642043548aad0af619b41398b1308d24bca039cd57004501be03485b680d71e44b1440698ade01ac3b1806b00d215bc5f8406b80d2165c2cc806f0e0601ac2b68023229e46ba037c5850afa062a035c56306b501a62b1835b0e3201a42bd85990b2e160c0c5856f151e01ac2ab84fb21fe1e9446795d080d701a42bd85990b2e160c0c5856f0ada29c2034c56f00d22a24034856f0ada15fc2ab86cd17a6119c2ab8693230901a62b6855700d215fc0a3882d23562ed2034d10b028d01961d18cbb0015018e1a78a3e80c30d3c520405f82062afa02ed2e92b5a1b2a02dcf9d1f8a10e47e74059855e2b9202bc0d127e900e61b98038801b193400640438e0a406a01fc659069500ee01b80c080730de4181403383462a72016ce4d05d23e5a012c6e50f1100567cb8fbb1fb5002e012800b005a3b3a005c0331f4e005473c800b0a1e3e8c01d8dfd03ba50c401c403b812e009201cc0251b62036c79d8fa4804b0094005c0151cf2002c9d68e42804b00cc7d380151cf2002c72180fb02960124285850f1f46046c3e7802527ae36bc01c8fa4804b005473c800b1c8600947679271048a0c441a491c11eed00ce00a8e790016390c07d859f1d9e00b49d34025802a39e400593f51c85002e0058057002a39e407f8025007600cc7d0403b80863e9401f800b002a39e42d88fa724f6003c7d140338016009400a8e7901fe010c7d2803300863e9400581b11b6206d47d4848d01e600fc0b380151cf201240a8927b08863e8c22784c100aa017c1a2402580863e940058025006716c47d34025804a37f40218fa500b2002a012c00b0066033c01240338126005473c81510fb61f5c07f800b00863e9407981670092016c7a781971f564844786826300aa11542278fa11f4600ec1f6803303061e6c2f3810b1e55016e00a8e7902a2002c0218fa501e6059c14a8f2b02123eac225825707860092021c05d001606d40218fa7088e36c406d8fa90916134402d8e9d28021f0442984d90956005473c87bb0fb203fc01f927b1f46465c254802280bb167c005403f8016167c01f405b833a002a02bc19d1d3900fe00a8e790016067474e80ff008636c47d3850b007e1f5c87480910b4616647d294031f51010e0d8800a8083122c06b89db120a213415c84de8073003c7d0400b802a39e4767814d0092002c7d380391d3a00b49ff93b903f2142c28783110fca1fa47d183b321d21fdc7d485b7001e113c7d0844312c636bc1a48db1048a3ddc077806e807306a4767802d00163e9c00a8e79029a3ea42db948d1bfa07e43f290e9034a36c4a21847f091a3e8422a9407081e3e8c02189dc801700e47d084571d9e00b40b580151cf2002c02e8e9c801700e47d0845702d614fc2cd8fa50b263ea40d28db109163b3c016850b001500e6767802d002a39e401c850b27fe3a740d280408073166c7d285931f52121c2208ecf005a05ac00a8e79029a01040fc92b91c721f943f482450fee2144ab581171f460fb425784031bfa185401c40418b363e942c98fa91d9e00b46d881cb090e110400a8e79029a07e495c8e390fca1fa425590e910a24e34a2281171bfa0ac45b28f4e8017005473c814d03f24ffc0058e9d034a36c201cced908be3eaa016c0df1f4a035c068802d1b6237f4270923e805b035c0688db126be37f2012c1b11b61005600a859f002a00e4012805f1b61009601c802d004a3e8a016c01502c2076ca1894511bfa00b406a8068804b015c7d08015004a3ddc02081b903623a747218fa71f5205746cc808c80af00540ed80251eee010401c81b903623a7472180fd1f4e015c7a781610b463e9406a87391bfa3eac22c8e3e80af390c02b80631ab203846fe8fa515e2131c16f40399f4e005401c8db10362010474e8e4301fa00947bb815d00b63e8c026843d0f62095412880651e9e3c347d080b70609016e0208e9d01fa005407580251eee05740b0943100d6083c3d8824504b2279c7d54039804a3ddc7d3815d00823a7400a816103b6016c7d1852d00d65144630802d01f2390c9398fa5007212247d0806100ca1ec202dc0411d3a00d40128f771f4e057400a816103b604446a5804d087a016c85487cf00e6521c7214073a30e01cc8eb405b80823a7404880251eee00540b0825504b201947a78fab00b6065c7d24041804a00543b393d3033a142c2968fa3033e36c40208dfd011e033c7d3843d009a390c01b8f771c82168c2988fa500ca016a012c01503b6352c31386ed01323cac04e80251f3d02760ed923d064a01b42be81e281330ca412f9313122900960128098812f0354046c5a31f49009600a81db01ca009498e82b32439016e6cb8fa0804b005402081db1a96189c3728161022216642bd926705be07340128300802b)) (q (ReplayFast.packedGroup 6 0x3f0c7314047857a03dc0d580cc800f4f1472c8b071e1e0154122804700ae388475a8e29088e00dc9d38007284d015e02a82451cba09ac5358e591e1e07e402b87e71f2223a43d740479cb23c3c0d281a7265a383c1e680cd1b4e4104223803514d6509a00bc087010a01fc0a48629019a005c0d38172802f24f47108f0f0afa16042c290930d6601b40fc80170fca0f5c8748d9b288a37b2020c5850b2e1e440608039010616742d08783013215f42c0808b1bb23b040208047278a424c043808500fe01b4359404780721614060808b1d7a1e3c5838a5301b629347a18a3e80833b0c75e8ec50b0a15f46c7848b0082461c72c80471d5a18a4aa140419d8a363c2458ec316e2384c0238ed51d5a394c31493c4802f37dc7c08f7d1efe3ce42238da9091605f40208f7b1ef20fbc00b406da1260b6c8c381ab00da4cb4a848a15014e2a9a04cc57d0b0a16842ce803901821e442cb8099010600e4060879101a606f40614099838e0af47e191871c4224f47488ead1cb20262041c0390182165c2ce85a10b0a16042be88b111263ba406580c9209e396401480832766388449e8e910132029206ac18514a103361e7952707a20f5c79b40a59d1a394c75f8edd13f63b0a04cc9791ce900e6045857d0b0a16843c7835d0b020b6c39893590182165c3a7803907060b841be80a501320cf40b481c7001a2a9c8cb95ab0c0e2a2451f828f01b502660b1809927de5512052c3850afa16141ae87310b2e1d3c19b8627230e1c040e380ab014a1e443c78a312b462a9201cc08b0f2242e406087830afa16142d0835d0b020b6c398935926ae231c01c80d5019a036a070c2a715bd036e3c88a8681ab08e405340398182165c06a8aa7007212a206acf3d01a9029e398874f232e463cad585d50bae029c259811307e600c206ac7910b2e008c7e18482819b022c1ae873105b603042be8585118e097ca848385014b1e447e180a4818b2e645368a7105a2298a052c78f150a0ffc544408b819a031406091ed0f02173c27c80ad0e9e044c2bb85a102ea165c052827700620fcc553808a81a70af47e183cf1e32549a066c185018b47ac060c3a5077a0efc06040c38f220af47e18e8f1d5a389c30f8dec81831e443c78a8914562a1c526870302ed022e3c78a89028e1c0c62d836880af3b047388e3500ae37e2040d53f280d01f697590f70d8901d656d81a315dd010e43a804280db0e0c01cc1ab06f500ae01580391b920b5400186cb015a1d4c03683090a2e5032036c16b0a2e14fa01cc02b05aa033416a8753015a145c017d3ab057500ae037800380ea01b401585a1000600bcb26903d1b4213d427980b3079500be2d0806d1b4200ac00180390102117427a80b3040e00bc0c395d480db168416a84f305ce033404583812c9a0e3467b402b8b420b54a2f909700ea593422e806d01e60e348e4802b060d01b684b80750b42593422e86530c9a517c6d09529058601b42778a1480db11743a98185018a54a416181c50932026a015c267005500be273859080071e4400187310e5a1bc416a8053007200bc03681070f0e527481e932d0cb609e403a964d00620fecad69251018101b6001873105aa0c24a94830d005e1cb4378803921be1e1ca4e903d265a196c13c964d282e0fec0c48030805f000c398802f05aa1a6402987530702193403a964d0caa11746d0952905860712017c0030e620b548e4819d02460e0495b807506fa19341c6964d00fa33dc17340038ea602b416a851d030e56940298753015a0b5428e8efd007201a4001864d0cea1adc35c86b507024bd408a8509005e0fdc04f808b00da368204fc22710d901b601c810f00a639b416a808104ca022c036800b00020f74775849f173101b6248820a800702b402980690ea60b5428e803909ce1c4c8a185a3000600f413c80d2807315f401c403f85aa02b418391e501a900e603680c305aa00fc1c080390ea60c4c06d81d50442027a06dc75306260b541c0903d070e0356108809f831a027a061c03f01c901b684b803f80ea01b40568299079600fa03ec08908ba11548ee903f060d00fe8e8827904ee027c32d803905aa06240188e67007e03cc0458054807f09dc8e8819100da02b414c803f05aa48c40408cb5040e13bc581807c811706744d28265061101b6036958c80eb0b5437c406d8102077c1bc80ad053209e410380d480730b54056808500fe1684036865b04f209dc14c808b013e1ccc03a8135018621b415d964d282e036c0b480e10071030e16a80ad01161ccc13c8277013e0a6432d819301d20c1c06180e681d31ccc32d807f010a02b492190df01cf5934a0b80e080eb0b54056806d01161ccc13c8277013e0a6432d85a100fe021403a91d101b6490c86f964d282e062401880e18a560fea03ac06d015a0a641e5406d8b4201fc04382d5015a1d4c81e838100da03842bf83cb01661cdc1c3807504b6172caf5903281c3425c16a808700fe01b407080e480db0b541c0903d00da057c4c140e5879640f2071c2790061036e091898281030b54040830902e20c3413281d4810305ac0ea82d502d6036c04085af2c9a033e1368cf6810305ac22d80810afa14fa040c0cf05aa0e0481e819d010205ac06d845b079602cc2d78da081c302cc5ef40db819a0b2206ac4ef01a70a440e540cf8ea6) (ReplayFast.packedGroup 6 0x19dc00481a1036e0304010402d80f2021c03085730b46007c3548057011a00242b09081011e06840ce819f0b3e355c005841725d210549ab8d91005a122c058408f803e1aa402b80090ac2023c0db80c30ed6192c2aa93c91aad030e37580c10aa90186043807900c21584004808f070a0aa402b8051a1020142030c057010e158403c801f00c215cc00486a90186015c043856100f2007c04682a900c215d42b980c52cb2002484080a7000103163548175018a39b40e7838514be0b2c2ee836c818b0024061c06f2b524eac50a81ab1aad0186004856121020aa402b801f0aea02d4aa1808f070a01461bb806100a103061f88d56816b05ac1b0408d801215848408a230ac2002484082a9147200242b09081003e009c2ba81951479009e004808d004d007e00485610e3219fc2378ee30aca420402b80b50356566426882a906ee152c00f80a7856a0142047c76f2c0e1dc203cc0090ac24204154805700f1021e2bc835a81070024b0f405d882e524c02e40578012588201fc2a7144500263c9803f0012021c01f8597000e015c041833f069e4abc5718b2f056a0e241d0887b18fa2f9410988068107020c382803f0b2e001c0539234810700fc02b800715c60e2404182b50b2e52f43448b2f011e029e43d8be481071b6c8844057810e00fc0038b86807f00fc590859700ae063c01f892280af0e8401f8793070a020c56f8ab10756015a041c03f0f26020c1cf8ac081070e141cf803f15560ec402bc34f055e1b62028cadb0c26288c1858a24807f029c1cf80a7010601443c98597031e015c0568d0119b6527c323864d018200fc0c2945d19b60e940ba91f5119241fc5378a8d05523334549403f8e66173c825803e818303043c98597014e015ca2e83a51a02197c16a808300a21c64061834716c60be484340c38b2e029c02b945d074a336c041922b030a1e4c54f40c18f26165c0c7808317c1015e3c98597031e029c04180510182015c3828707166d03061d283af01aa400a02bc79301060144aed87191602254457f894f068e5744349877f119a232c46880570462413443a87a7219652d41f380d108961862053c79300a2020c003842e8107020c2cb80a7068e310c1d78935070a063c0438b7e814f0ec415a808300a2165c4a1911d11a22d4c3d3867b031e0e141f0834f2a160cec57e408380a2165c00392df075609cc0538685056a250c88e88cd16a6020c0c740a787560e2431e8273000e4b7c1b380510e321e4c2cb8a510d26418446688c910365364580833b28de197c2008195189e2d3c2c38b5a80a31a4c1d88051014b09d404cc3890e324184464881b06d60b3c8d9810129b2233482692650ef222a41b283550ffe18f4153922f1176174c049835301a207e43f187e50f861f7c3f7924902f606544ac94370cda087c143405181321e4c02887190b2e576cae8877f161a233411782d3014a0cec1d0887b0cbe2e2c4b786070c1622e45c040a58d2609c43a38b7910f651bc5c5952d16dd026602887930b2e026405287192bb61dfc1cf8b3b0e6a08bc16d818f014e21f49f7833507762912053c7350bfe194c82b8a44814b0b6c38c885b1a020e74a2e86470cbe19fc05285b9214e23344b78607014e2ec43498271189e0aa45fe40a78e6a17fc8258386814b30143bf8735045e412c30285ff29f20c1a04cc2db00a21c643c985970b761a2c04c885b1a020e74a2e865f0cfe0e9483088cd0552029c4b780a4814f16ec30580a5975e3d745fd4099ab92542c38c80992bb6589204cca9b25a62912045c34f1cc101462cb8051031e1a141d8894303862332028c6670e320144169808b0c2630dc1b888988117021c02880ad0cce0ad434287190e8e165c0458099128617ec46688c911a21834402887910361e9c82e84d1014a09fc1c482732bae06bc05584631e7e269a052c8050cce165c5b68b81293e1cd41c288771ea202ac94a4099875651bc5b6408b8762120433382b50e32250c2fd88cd0c0e183443c8b812c861cd43bf965b16ed021e154827c80c30ad4043806114ba0eac36c40518b2e001c04594f32bb60142045d5c929e6576c52040519616014444d4087aa22184c1638a388107199c1c2819880db43643bd4063a52e10cc27986ca807b388c7dc867700790166003879480af0ebc1a3873e808f1a44335400997de001e003858514b216140048a4d0b0a1e443c78a89074e0b3438f83470e060e2c31a871120aa204c41488ab1042079c18f83e107c652d412b80dd089614c4492919513c1005e530838b072e2afa004c0070b0a29642be8585000e002400b85510b85002600480178b0a036ca5e8a3e801316143a585a50b2e002462c8585000e1e3c48580db145609cc15a898f2992540a004c0070b0a1e3c48585770afa16043c28731230e3b9454480db14ea0d6c51582fb0cc609cc4c78009036622da003c585002e001c19f8b070afa461c39e806280730d3c59940178b0a03040038017007101061a38a4e802f1e043a7878f0b2e1e4406080070b4216042be8577102e02b408985cf02ea0cfc39e91ed0a12086c0d282bd07e64aa406d80c5002e120a01cd1eb146d001e2d28006802f2bdc02c86f51e0e1bba003c7830afa16142d0859d010600e406087910b2e02640208f0f002e4f140238007251a03340d38e2927ea))) (q (q (ReplayFast.packedGroup 6 0x362c7f8831d15ae52d4303813a804f232c43a88cd070a035400b8775016647bc0fe917104f209bc1cb8abb004e2b3c41686d312b2008c2ab87590b7252d4069820315b503561cb8395156102ce1cb8017070a426c5154027802e0e1495b80e121360b6c1c08027070a005c84d80d509ce19341c283b1015a47d483280230ada15a4a9b86ff0176103405c80b312f903863ba801701c2160c06a40e18b0647ba013c059004d036e1d68aba81ab0e5426940d38312538a060c017070a0782020c69d214d00fe2c2800721a2010c34c95bb0e26010401f8a85202a1e2c7978233149902de15780e08087161402140639f720b0424d40418e620104ad887310e5a010480a86f30b021614060800700c60af40158a371f0a37ec14e8f2680c7010400386f30b4603c415e82bb04d6126c05b837a80831614398872f000e034c03b858100821cb42cf8fb500ee48740008063068e0a9c55d40638002466c0318fc281a7001c37985810b0a0304398872d21820a4a015c39b00550106020872f0b0a28b2060d1a51dd20e0a020c5850e621cbc0608a4f00823d6a068d0c7072e0a9c89040cd8e3222f446591a1279900e6238829a8013002401c409180120242009c0090025032e00494fc8193002465d40c58012085a061c0092271016600480588183002454740b580122dea057c0091785029e0048b228133002458740978012265204ac0091321023e0048bf0811b00244964089801224a2043c0090745020e0048b3081030024599407d80122ada03cc009167901d60048aec80e70024573407180122b52035c009178d01960048bf480c30024603405d80122f8a02dc00917d1015e0048bd280a30024596404f80122b82026c009170901260048bbc808b0374022900a806301c417082f7070611e423d82e300610116224844b1d5d010e15e803f807e2a1c003804e807f00f434c806b0afa29fc0a3857722b20d6a01ec00915110076004801c802f002400b403b80120192019c693013100b602680490a29007e17080e3070500763508058803316ec3458c4e8013002400c80270b0a007200dc16b29410066004961f003a15dc2b78f4d0dca161433b8699003613d43a684ef013608942d1801911220ccc00f859b0dda588c25384f3102a4584016803302420c8c0e389450c0900ce188817f00021abc0d3803f069e00be73b8ec727723a6a016d3e51f9618b200fc01b003a15bc004961f0aee1d3407a82bd0cee205434c8f4d112213bc11286e50dda56fc04d85850b4600648b090df0671006e019802d003e0074b11856f0eea002433b88150afa1a64144826b0076006c173802f00dd00ee316934308b216dc0db807280670af4016c01f003a002401e96232c3e15dc5958adf17c209f41a78b832c5e20342f28be680533e5c7c6848b1b59009e15e8fc30001007e00481e8803b002400e906d00460074004805701062054005856f0ede1b943b8864b0c8e41b4030801f1aae0204ad4841725d210542fe85b701124d5cb2487690002025c56d860b06ea2bca00fc01d004e002440a856f0066007c0cf8ca900b5007e00e856f00c2020c00485b7003e4d640768da0803f0024836856f003e2852013c815001241b42b78061010607f42db82dd0afe160c9d58a15016a391a00ec56f00660184041805700120e1401385b7003a56a4021857f0b064eac78486a9045a414c6ab81bd247e00b405e8e1f23f258e4014820f061e37c4000807727ee02540f88d8d1de600eca138723156900b6a98802c80870024030856f004e16dc29a839f0066010c14f8a588087020c51f401d801201842b780270b6e015c04183b5006600742bf93ab1e12414c02182bb00ed010e2db857f1e124eac29a8719074a47d446588751fd61cec3038043058a2bfc0004043aa4a58ac29f401d8066002488886e500ae15bc03080270b6e14d41cf8083003a1504022896b047a549405d85910a7a146c02a862103a60eac14f91f51482290c02188ca808b00cc02b856f00120e7c1c28050804f0e7c2b7803300c2020c02b800903fa06dc013896b008a3c6a013c1fd03ee0e7c019808300ba009c1db8a5680bb06dc0fe839f0ade00cc030808300ae002403a805d1aad01d66ab8417008b0224b248001014e0dda019c01d0106015c2a080750ade0184004803303fa16dc2bf93ab1e1201e405782c5008901e62b78061001207f42db857f1e124eac02b82bb0059018600e854104fa020c2b7801d0a82015c004875500c2068c03a823f12660bba030c06101060d8c584406180c2139c277805700f22b6c0118195176d01e604183ab004601e44068195163901e62f68ab080c3020c00e8057001201e4836838506be0ddc0308b0916fe204455f406180ae19fc2b784d107560814030407989a2008c1af837700f22c245bf9511157d01e61d5848100c34b2456d405b950e29642408a2a803b00741ad402d8cee385a00fc16b1c8d00762b98561005a0bc41c2808700f2023400f805705521aa403095ad003a05d48028a5880433e1c2468dac803b00242b085a30cee0bc404784e50b3613cc2b990810042071c328913d0992412403e820f0bf2016c00e8cdf284e09141a6924b016336b47cb848d1f0d023e00481ab091e0082030c573003e1aa4004867700ae01840378f09005e385a030c56105e2) (ReplayFast.packedGroup 6 0x1c6404b809507621a4c7b995d110fe056c46588d110ea1e9c01c8cd680b7005c0644057802e015c02c803300f9015e2f680588093005c01e857f008f01641d891f511a21e9c40b814d07c20ab415588cb10ae1a4c38c80571c3a22ec03e8075011a02241a8853710fd010600e80df00cd00e62259588802f0d6c02d803901c601640208049009a005c023404180b6038c04780a500720064061854508fe0164172869300e21df446688c9009a2014424881b04ea013c1c490c32bae0b3c336804100b21c6425b88bb07be0564a1b81f9050e1f941288e5e80b7038c04780a5003205441cd82d501de03b42ab8471007a07f484b80d304ee0a6c3ce809f019e049200cc0ad003100e607580f3014a023c2ab80e3015a00640778471215e041c01c80c100b640dc2c1813c80b702ec07780ad0816016ca20812b0bea0d64048405b92fe49dc073403981de03ac2ab84710ea60e6c05a81050dfe028401c401980b2030c0118467009e1c64349877b0ce61dfc13888cd0032222c117805b0b72043c02e40b5ab1a00f2052c0e307620162047c03d0afe023a038c0590d2601c405280b4811f038c01e8583011d041e2b6810681c700f41ad816102fe1c0c01380b31182230c3d381812b2a038a0c0c703118219c4169945f02c609cc1d48180800f15fc003417f85ca009c0bf4155a11a0c9c0aa417f8d2600b436b83b10ce205fc45f88cd0ebe1b3cae8417f804615b41388671054e20148268f570516220c86580ab288604d43dd84630fe21b7c9d8416186b60e6c0bf8163016619c4368803d0b0605820bfc7030e32048634984eb005901ae33895e680cb072c09081c680c301840328c3f00d505f684d803c82db04440fe816c807325f401c40cb8762032a0a2c1450bc102460a2809082f705141af4179828a4aba002c1450009032e0a280ca82ef051494d40c3828a030a0bac14513dd05ce0a28bf882df05141e5416d828a16420b4c14517ed059e0a28b2e82c705145c34161828a2efa0afc14517a905760a283c482af0b9401d4155a0e22d0a06ac5830079023e06a80492c8a015a02cc145011d000e001805882a3517c01e4033875609cc019414f8afe00f20a6c02700a2009c1c9804e82970b6cacb40cd8e3a21bc8bc80cc829315e401e4147a9e20aea0a2c585007905065599553166904fe0438a1481e307f401e40dd857603c49d5806e8147028c25f947c81b353fc01e405381b203746c940038736000a021c185007900fe0e48cf519a500e601c85d90535007600e81e8807b00f401f8a2b2bb62a2a01ec053007a28ac4c788b71fca00fc8538a48807f010c01f803c80a7014c021c04314b1014e01e80270736002c02288b71fca014a021ca2b027e00f433880430b021b4453a413f9516353401e413da6e6535a09dc37f265a04ec171829a827719f4238932d06fa062414d40638cde446202cc06300b100fe01f8058805b00b402c4045808a0162021c04300b100ae01580588007000c02c41378936016209acf5500b104c67dc8058825f090402c412d84760162095c2ff00b104966688058823f192402c40c18182016208ecdb700b1046e11b80588233329c02c4117ac9a016208ad44b00b1044eb1b80588223459c02c410fab160162086d62b00b1042e20480588213549402c4107ab6a0162082c5eb00b1040e2e580588143028402c41018d72016207dc6b500b103de358805881eb1ab402c40f38d360162077c67900b103b6277805881d7139c02c40e989ea0162073c6c700b10396365805880c7425c01581fb00c5001e0038bd481c7001c5ac40e1800e2cba069c39b01a50356003808e801b196400640cd804e4f32060c6f704f502de07a82ba807319f4111803880b3016415e80b70001019e0ad81f9183e1fa2029c007214e2a2a01fc007114e001c013800b007e0e94381839b00a628dc0684045931e00b2021c03d0086019c53a835b018219bc3488044818315dc54540678aea0d6a022c02725c1010e01e835b0e06010c022867909de566c05595a301650116021857714e5010e2ba8042806306440184043804e29d434892e10ce228aa016c05315c644cc06a835b005a009c7f68147004e4f3431c86330c763fb489889870e063ca438c8a2b09de010c2c1857f019a1ddc5678ce915ae215c43a88c920fe15341d887190eee23443d388cd209a244c188804515ba1cd430e9126808b14e429b8719083e41f461f84350a2a019c39c83e28087009c9e6863300861c643818a2b004e44cc8988fed279a261c31d83b12ba22334465904d10ae21d439d8607028e13bcaaa8719159e2b742bf8ce92b3e2b5a021c583145500b606a835b1456160c0608acf0ada19e42778abb075e010c0138827182e037415283470e321c0c5158691019a222472d919910ae14d40ad844b1b1643bcad7857f116613ec0168913008903060608ace81ab15e451540c1905a051a059cae300a716145154043aca2009e060835b004e0e5c021857d0afe28d2021c027002e0e541cb8043157200fc1df8a228087009c00b8397008656945714043802e009c059839722b228d40218053144d02ce00b839715d200fc1df8a2c804f005c0138185072e28aa013c39701662aec1d787250ef6232c43a802701aa005c3ba80b323de45c413c83971576198c3ad866f0eae)) (q (ReplayFast.packedGroup 6 0x5c0158090800b07fc0028007004e002c006802d0ce2052400b802b00de044401180eb0ab2372c5a6400d800e00140ff800d0292005a006c00b004e00ac03780eb241e22dc7f2900902a9002e0a48017005605e2003c00102ce1c64ae8800111921e840228050800b000429a800502ce205c38c80c52c7d00162ce8005070a05ac0b8873d012205e402f871902ee1dec46487a1211d00160b581710e7a002c013809080030b940a682e5001a00ec0a4800f000a00340008007026e0362003c2e5000e10a485b8753000a000407680e901ee040405b80232b7e195408d834f0042004c7cc8f270df658d2007c00d000a000408b80d8801b0524006800700120b94043835b0ab2008c007800501da155c00a803d03fa53fc00f935f25510056006800700120b94043835b0ab2008c00780050e16362c794817b117e22dc4028fe501b2001c2ac802301da155c000826f2552049405582a50e320a2cb278ace801f0b940438005000e155c3a98001020a0474083837304ee051ca548acd04ba009408a86fe801b00140be8009005a00247fc88b7201201ac0b1800d25ad001e003803d000a0004172800f29fe04dc08b859b085242dc0348014801f055c003c00f076200f42bc8009016619c4172814d241e230c3d388bd10ea22fc402870b2b460a9c1a78f57006a0fa410a80d702ea001c38e8feb108e0a12007c03d0af20024172814d241e230c3d3800f00f602ca007c03d0af20024172814d189a483a006c3a902c500161d9800f005e0014006803d0b06061401f80a8801b007423f802f001e00141bf83b3001a0b9440b835d0402169405e8028803b00bc0078005265a0ecc00680010046070409a801d03fa16940cf813702890076002800f05ca205c1ae801d029a3dba00ec01d005e0b940078005265a00341d98023027608ac018881706ba000406d80cb07323dd47808ebb08923e6c10c80df09be2d4c42788350c36179c12182331e4100c6002800f001a0b9440b835d1efa3dc406d8399019500161d9800f005e0034172881706ba00dc002802301de11c402180bb035606f40db82e1007a160c0638041006237e471a861f1d2d01066ec8297053a3ab4adf8ea88063008c07780410062370471b829d0b3a04b4712403181be00f402093a727ea15fc07c80fd1ca2050c0b28e98800b0ecc007802f006200dc065870b01b619c40028385001a0b9440b835d0002156403191691f163e5445b844910ce43fc37084fd0eca48e47c7859d1f2d00de017800f07660034172881706ba00047c0803708fe00f42bf8046806f00747be8f830892008c0778043017606ac0de81b71d2a38c475e803702a6037c26f884f0f9a066ca438f231efe56fc2ce812e808703bc0218316805f003c172881706ba05dc0648056801f0e941d9800d05ca205c1ae800102ba05bc0fe818503e215fc0f9800f08fe0d9c017859d021a0126084853e805f39640178ec11d2e39c46fc8f0f03f203fc04990aa805f007472c93df1f22137c42588530fbe1fac5b48dd91d1a25d4729400f8af20b9440b802f00121c2c007402f8afe0ecc172881706ba011c7cb400f81a200b2006c00d0b5a169c103400d801a0b9440b835d0b4200f40c281eb02ee3e12006c5a101e200340e3802f007a03b401182e5102e0d742bf8f2d0b361a940588e9b1d8e39dc7c993ff001e466a023c57900460274023400d80920034078804b005e0b9440b835d001606f46fd8e9b1d8e187c71d400d82ba0032024c00d02ba03b43a9811e805f00f40f9800d81e203b407482e506ba16840248cf5038e003409f848f0ea600ba024c2e506ba00f40fa85a101da03ac91f81cb010e1d4c051947d04f200be0818076803713ec2a34001829e000406a86070036016405786910115006e01380010c0e0d3c024815e800300f402e805b0a160b94030859501aa142c172805b007601740a480610ea603a407d80f50136006c0fe86bf0002014c0c280c30c0e071c032904900ce205c6938f93005e39dc28684d680cf06140fe83bb2c323c2a00dc18503fa169c00d81c680c307f4037941300c209ac06e406183fa00ec025800b030a008c098800129fe205c1d98ec71d36454c01481bd181238ea02ec05b0a160354303814902da017429a80590e461a4c3bb88cb10ea1c1c39d405d80b6142c06a816d0a6a1c2c303802d1ff222f443a881880b7181c01e857900121c2c02d8579001202cc38e8ff91a0622f202dc7230241015e0438f6e80ab04a4744404b80560532024c7030842396c4558633261500e60049133131d002600b8059009200e400480230e32012c040807d08ce19cc01e94ff077605341d8826f0efe22ec447822f067e052c03c404b809e576c02c401f81de11c4a7f8185077609dc0fa81390535002602c80170e32007c04080750012228a00fc0590e32012401c83b1002e00f4a7f857f029a09bc34995d1119a232c826885710ea007c05f82a10546432c15682ab009601f404480731fd63dcc29b8350803f016438c95d1119621d442b88cd110a4414076856d29fe4aa405d8aa707fa09dc329814d077615fc0c281fd05b607d409381330272160c00f80b902160ed402a811b00ae181c08982a500da0d3c39c85130105015e02c87192c8e050403080830d56029a01cc01700ae026402d834f00b2) (q (ReplayFast.packedGroup 3 0x134019804e8017000402880058292001c0b581650a6a0014188807f010a003400b802d00221c6436e8607001500460068005000e0b4c188802d0ce205c42fa80ad02d614f429a8045117a21d400986070022257c43780cd02d21c6c08c81728027005c0b5816500fe0214005c10d0046027400582bb01c900360008167000e14d438c800d004600b401c86dd0c0e0432006c719004e58f47f6400b800216bc2d380551c99001e0ff800b004e003408880231fda22dc7f290a70002001c0b3400d80160524006800f807200b2006c001000e0382005c00100a2001e00281ff02460d64aac803c800b052400281ff000e) (ReplayFast.packedGroup 2 0x5240a7835b000200f40038009000a01640288003009a0eac00c40078002001c0118005002e003c0b34007804e027400391ab105a03545da4007813a481445b886708ce006c0af4005800a15b406a804902d90016005800702d605c439e800500b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30792 : (runProg 6 (evenMask 217) (s30792,get4 s30792 0) p30792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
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
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h60 h64 h78 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30792 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4632,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1734 u42 42),Z5834,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2662,(R Z7008 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z169 68),Z3786,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R (R Z5013 u15 15) u42 42) u106 106),Z1088,Z1088⟩,⟨Z1928,Z6193,Z1928,Z1928⟩,⟨Z2806,(R Z7277 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z404 1),(R Z4116 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,Z5323,Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z7512,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z626 78),Z4380,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,(R (R Z5546 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6716,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨(R u111 Z3243 111),Z7701,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4732,Z892,Z892⟩,⟨Z1787,Z5989,Z1787,Z1787⟩,⟨Z2699,Z7089,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 Z1153 23),(R Z5049 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1972,Z6278,Z1972,Z1972⟩,⟨Z2859,(R Z7382 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z472 78),(R Z4172 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1370,Z5368,Z1370,Z1370⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7578,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4475 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),(R (R Z5668 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z6823,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),(R Z4946 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1831 4),Z6061,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7132,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3878,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R Z5111 u86 86),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u111 Z2008 111),(R Z6346 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2905,Z7438,Z2905,Z2905⟩⟩,⟨⟨Z541,(R (R Z4274 u42 42) u106 106),Z541,Z541⟩,⟨(R u32 Z1395 32),Z5417,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z6554,Z2295,Z2295⟩,⟨(R (R u60 Z3077 60) u64 64),Z7639,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4548,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1598,Z5717,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6890,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z7807 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z4977 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,Z6122,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R Z7226 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4066 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2058 112),Z6406,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2928 57),Z7472,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4328,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),Z5498,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2377 112),(R Z6626 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3181 u64 64),(R Z7672 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z742,(R (R Z4573 u42 42) u106 106),Z742,Z742⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5775 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2609,Z6953,Z2609,Z2609⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z5856,Z1739,Z1739⟩,⟨Z2667,(R Z7030 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,(R (R (R Z5019 u15 15) u42 42) u106 106),Z1098,Z1098⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7289 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4128 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z5330 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2131 u106 106),Z6478,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),(R Z7521 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4392,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1502 32),Z5564,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2444 111),Z6734,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u111 Z3257 111),(R Z7717 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,(R (R Z4910 u15 15) u86 86),Z914,Z914⟩,⟨Z1803,Z6006,Z1803,Z1803⟩,⟨(R Z2714 u124 124),Z7109,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z225,Z3858,Z225,Z225⟩,⟨(R u23 Z1186 23),(R Z5056 u15 15),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1976,Z6298,Z1976,Z1976⟩,⟨(R Z2883 u64 64),Z7412,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4181 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R (R Z5377 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2230,(R Z6530 u64 64),Z2230,Z2230⟩,⟨(R u57 Z3014 57),Z7595,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4496,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5678,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 Z2492 112),Z6830,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3341,(R Z7765 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4951 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z6074,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z7157 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u87 87),Z3882,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u57 Z1239 57),(R Z5132 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2014 111),Z6361,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2909,Z7444,Z2909,Z2909⟩⟩,⟨⟨Z546,Z4284,Z546,Z546⟩,⟨(R u60 Z1403 60),Z5450,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R Z2319 u47 47),(R Z6566 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7645,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4557 u42 42) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5745,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,⟨Z3412,Z7818,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3735,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z4994 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z6138,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z7232,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4081 u15 15) u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R Z5164 u86 86),Z1300,Z1300⟩,⟨Z2066,Z6418,Z2066,Z2066⟩,⟨(R u121 Z2932 121),Z7481,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4336,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z5508,Z1450,Z1450⟩,⟨(R u78 Z2384 78),Z6646,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3200,Z7683,Z3200,Z3200⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4584 u42 42) u106 106),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5781 u42 42) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2623,Z6967,Z2623,Z2623⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z4688,Z859,Z859⟩,⟨Z1761,Z5914,Z1761,Z1761⟩,⟨(R u60 Z2675 60),Z7042,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1132 23),(R Z5028 u15 15),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1957,Z6234,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7334,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4148 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5339,Z1341,Z1341⟩,⟨(R Z2210 u47 47),(R Z6491 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),Z7540,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4413,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨(R u111 Z2453 111),Z6787,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨(R u112 Z3298 112),Z7725,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z922 23),(R (R Z4917 u15 15) u86 86),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R Z2718 u124 124),Z7119,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3862,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1195,(R (R (R Z5078 u42 42) u86 86) u106 106),Z1195,Z1195⟩,⟨Z1990,Z6310,Z1990,Z1990⟩,⟨Z2895,Z7425,Z2895,Z2895⟩⟩,⟨⟨(R Z519 u15 15),(R Z4186 u86 86),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1387,Z5388,Z1387,Z1387⟩,⟨Z2235,Z6538,Z2235,Z2235⟩,⟨(R u121 Z3038 121),(R Z7617 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4514 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5698,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 Z2498 112),(R Z6847 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3355,(R Z7781 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4962 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z6086,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7177,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R Z5142 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z6377,Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z7454,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4299,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u60 Z1409 60),(R (R Z5465 u42 42) u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u111 Z2334 111),Z6578,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7654,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z732,(R (R Z4565 u42 42) u106 106),Z732,Z732⟩,⟨(R u32 Z1609 32),(R (R Z5757 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z6912,Z2582,Z2582⟩,⟨Z3418,(R Z7829 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3743,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5000 u15 15),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u117 Z1907 117),Z6150,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),Z7242,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4086 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R Z5182 u86 86),Z1311,Z1311⟩,⟨Z2072,Z6434,Z2072,Z2072⟩,⟨(R u121 Z2937 121),Z7495,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4354,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5530,Z1472,Z1472⟩,⟨(R u78 Z2394 78),Z6666,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3208,Z7691,Z3208,Z3208⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4588 u42 42) u106 106),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1692 65),(R (R Z5788 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z6976,Z2644,Z2644⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4706,Z882,Z882⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u60 Z2683 60),Z7077,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1141 23),(R Z5042 u15 15),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z1965,Z6254,Z1965,Z1965⟩,⟨(R u117 Z2834 117),Z7348,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R Z4156 u86 86),Z440,Z440⟩,⟨Z1358,Z5357,Z1358,Z1358⟩,⟨Z2219,Z6498,Z2219,Z2219⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7567,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z645,Z4420,Z645,Z645⟩,⟨Z1518,(R (R Z5663 u42 42) u106 106),Z1518,Z1518⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6805 u64 64),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3318,(R Z7732 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R Z4938 u15 15),Z958,Z958⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7126,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3874,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1200 32),(R Z5087 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2002 u47 47),Z6326,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2901,(R Z7433 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z531,Z4258,Z531,Z531⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z6546,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),Z7634,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u78 Z693 78),Z4532,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u23 Z1571 23),(R (R Z5712 u42 42) u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6877 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7797,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3721,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z6102,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7197,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u48 48),Z6386,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7460 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4310,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1423,(R (R Z5472 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2356,Z6606,Z2356,Z2356⟩,⟨Z3177,(R Z7659 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z737,(R (R Z4569 u42 42) u106 106),Z737,Z737⟩,⟨(R u32 Z1617 32),(R (R Z5764 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2601,Z6935,Z2601,Z2601⟩,⟨Z3425,(R Z7842 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5007 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z6170,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),(R Z7256 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R Z4100 u15 15),Z387,Z387⟩,⟨Z1325,(R Z5189 u86 86),Z1325,Z1325⟩,⟨Z2083,Z6453,Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z7506,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4366,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1487,Z5538,Z1487,Z1487⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z6686 u64 64),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨(R Z3233 u64 64),Z7697,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4606,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1703 65),Z5810,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6986,Z2658,Z2658⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4634,Z811,Z811⟩,⟨Z1735,Z5837,Z1735,Z1735⟩,⟨Z2663,(R Z7015 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z170 68),Z3787,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R (R Z5015 u15 15) u42 42) u106 106),Z1090,Z1090⟩,⟨Z1931,Z6194,Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z7278,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4118 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1331,Z5326,Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7514,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4382 u42 42) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1499,(R (R Z5547 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2436 111) 112),Z6719,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨(R u111 Z3245 111),Z7703,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R (R Z4905 u15 15) u86 86),Z899,Z899⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨Z2704,Z7093,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u23 Z1155 23),(R Z5050 u15 15),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1973,Z6286,Z1973,Z1973⟩,⟨Z2878,(R Z7387 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),(R Z4174 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1372,Z5371,Z1372,Z1372⟩,⟨Z2225,Z6518,Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z7579,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4476 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5670 u42 42) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6825,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3335,(R Z7753 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),(R Z4947 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1833 4),Z6062,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z7136 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3879,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5114 u86 86),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2009,Z6350,Z2009,Z2009⟩,⟨Z2906,Z7439,Z2906,Z2906⟩⟩,⟨⟨Z543,(R (R Z4275 u42 42) u106 106),Z543,Z543⟩,⟨(R u60 Z1398 60),Z5420,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2302,Z6561,Z2302,Z2302⟩,⟨(R (R u60 Z3078 60) u64 64),Z7641,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4552,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5723,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6899,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7810,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3730,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4991 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z7227,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4068 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z6409,Z2059,Z2059⟩,⟨(R u57 Z2929 57),(R Z7473 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4330 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5499,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6630,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R Z3182 u64 64),Z7674,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z743,(R (R Z4574 u42 42) u106 106),Z743,Z743⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5777 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2610,Z6957,Z2610,Z2610⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4678,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5859,Z1744,Z1744⟩,⟨(R u60 Z2668 60),(R Z7033 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3800,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,(R (R (R Z5020 u15 15) u42 42) u106 106),Z1100,Z1100⟩,⟨Z1939,Z6214,Z1939,Z1939⟩,⟨(R u53 Z2817 53),(R Z7292 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5334,Z1338,Z1338⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z7525,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4398,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1504 32),Z5573,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2445 111),Z6742,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3259,Z7719,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u86 86),(R (R (R (R Z4911 u15 15) u42 42) u86 86) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1808,Z6010,Z1808,Z1808⟩,⟨Z2715,Z7110,Z2715,Z2715⟩⟩,⟨⟨Z228,Z3859,Z228,Z228⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5074 u86 86),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨(R Z2885 u64 64),Z7418,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4182 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,(R (R Z5378 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u111 Z2232 111),Z6533,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3015 57),(R Z7596 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4506,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),Z5685,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2493 112),Z6831,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3351,(R Z7768 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4952 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z6077,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z7162 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u87 87),Z3883,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u57 Z1242 57),(R Z5134 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z6362,Z2016,Z2016⟩,⟨Z2910,Z7447,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u60 Z1404 60),Z5453,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2320,(R Z6568 u64 64),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7646,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4558 u42 42) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5753 u42 42) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2576,Z6905,Z2576,Z2576⟩,⟨Z3413,Z7821,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z4996 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z6142,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7237 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4082 u15 15) u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R Z5168 u86 86),Z1302,Z1302⟩,⟨(R u112 Z2067 112),Z6422,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2933 121),(R Z7482 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R (R Z5522 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u112 Z2388 112),(R Z6649 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3205,(R Z7684 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4585 u42 42) u106 106),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1659,(R (R Z5782 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2634,(R Z6970 u64 64),Z2634,Z2634⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z4696,Z864,Z864⟩,⟨(R Z1762 u106 106),Z5954,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2677 60),Z7071,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3823,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1134 23),(R Z5032 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1961,Z6238,Z1961,Z1961⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7342 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4149 u42 42) u86 86) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5352,Z1347,Z1347⟩,⟨(R Z2212 u47 47),(R Z6492 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7551 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z637,Z4414,Z637,Z637⟩,⟨(R u32 Z1511 32),(R (R Z5653 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6792 u64 64),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨(R u112 Z3304 112),(R Z7726 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R u23 Z935 23),(R (R Z4919 u15 15) u86 86),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1816,Z6030,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7120,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨(R u32 Z1196 32),(R Z5083 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1998 u47 47),Z6314,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2896,Z7428,Z2896,Z2896⟩⟩,⟨⟨Z525,(R Z4188 u86 86),Z525,Z525⟩,⟨Z1388,Z5395,Z1388,Z1388⟩,⟨Z2239,Z6541,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z7622 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4516 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u23 Z1564 23),Z5707,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u112 Z2499 112),(R Z6855 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3357,(R Z7786 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4964 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z6094,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7191,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3903 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R Z5143 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2033,Z6378,Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z7455,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4300,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5467 u42 42) u106 106),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u111 Z2336 111),Z6594,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7655,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z733,(R (R Z4566 u42 42) u106 106),Z733,Z733⟩,⟨(R u32 Z1611 32),(R (R Z5759 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z6916 u64 64),Z2585,Z2585⟩,⟨Z3420,(R Z7832 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z5001 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z6154,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z7243,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4088 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R Z5183 u86 86),Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6442,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2938 121),(R Z7500 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4356,Z595,Z595⟩,⟨Z1475,(R (R Z5532 u42 42) u106 106),Z1475,Z1475⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z6670 u64 64),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3209,Z7692,Z3209,Z3209⟩⟩,⟨⟨(R u111 Z751 111),Z4592,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u65 Z1694 65),Z5794,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6978,Z2645,Z2645⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,Z4708,Z885,Z885⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨Z2689,(R Z7081 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 Z1143 23),(R Z5043 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨(R u117 Z2835 117),(R Z7352 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4160 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1363,Z5359,Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z6502,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7574,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z651,Z4472,Z651,Z651⟩,⟨(R u78 Z1532 78),(R (R Z5664 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6818,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),(R Z4940 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1825 4),Z6050,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7127 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3875,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z5092 u42 42) u86 86) u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2004,Z6330,Z2004,Z2004⟩,⟨Z2902,Z7434,Z2902,Z2902⟩⟩,⟨⟨Z532,Z4260,Z532,Z532⟩,⟨Z1392,Z5408,Z1392,Z1392⟩,⟨(R (R Z2264 u42 42) u48 48),Z6549,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7635,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4536,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1591,(R (R Z5713 u42 42) u106 106),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3725,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z4971 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z6106,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7201 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4052 u15 15) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,Z6394,Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z7467 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4312,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),Z5484,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6610,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3178,Z7661,Z3178,Z3178⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4570 u42 42) u106 106),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1618 32),(R (R Z5766 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2602,Z6937,Z2602,Z2602⟩,⟨Z3427,(R Z7845 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5008 u15 15),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u117 Z1917 117),Z6174,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z7264 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4104 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R Z5192 u86 86),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z6454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z7508,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4368,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6694,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7698,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z786 78),Z4608,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1706,Z5824,Z1706,Z1706⟩,⟨Z2659,(R Z6991 u64 64),Z2659,Z2659⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5853,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,(R Z7021 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z171 68),Z3789,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R (R (R Z5016 u15 15) u42 42) u106 106),Z1093,Z1093⟩,⟨Z1933,Z6202,Z1933,Z1933⟩,⟨(R u53 Z2808 53),(R Z7282 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4120 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z5328,Z1335,Z1335⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7516,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u78 Z628 78),Z4388,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1500,(R (R Z5549 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6725,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨(R u111 Z3247 111),(R Z7704 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z911 u86 86),(R (R Z4907 u15 15) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1789,Z5998,Z1789,Z1789⟩,⟨Z2705,Z7096,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5052 u15 15),Z1182,Z1182⟩,⟨Z1974,(R Z6290 u64 64),Z1974,Z1974⟩,⟨(R Z2880 u64 64),(R Z7397 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4175 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1373,(R (R Z5374 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u111 Z2226 111),Z6526,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),Z7586,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4490,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R (R Z5671 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z6828 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3337,(R Z7758 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z970,(R Z4948 u15 15),Z970,Z970⟩,⟨(R u4 Z1834 4),Z6066,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R Z7144 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5128 u42 42) u86 86) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2010,Z6354,Z2010,Z2010⟩,⟨Z2907,Z7440,Z2907,Z2907⟩⟩,⟨⟨Z544,(R (R Z4276 u42 42) u106 106),Z544,Z544⟩,⟨(R u32 Z1399 32),Z5430,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2304,Z6562,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4554 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5730,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R Z7811 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z6129,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z7228,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4076 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5161 u86 86),Z1288,Z1288⟩,⟨Z2062,Z6410,Z2062,Z2062⟩,⟨(R u121 Z2930 121),Z7474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4332 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5502,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2382,Z6634,Z2382,Z2382⟩,⟨Z3183,(R Z7677 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4576 u42 42) u106 106),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5778 u42 42) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2611,(R Z6958 u64 64),Z2611,Z2611⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4680,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u60 Z2671 60),(R Z7036 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z175,Z3801,Z175,Z175⟩,⟨Z1102,(R Z5025 u15 15),Z1102,Z1102⟩,⟨Z1942,Z6218,Z1942,Z1942⟩,⟨(R u53 Z2818 53),Z7296,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4134 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5336,Z1339,Z1339⟩,⟨Z2193,(R Z6489 u64 64),Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R Z7530 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4400,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,Z5576,Z1505,Z1505⟩,⟨(R u111 Z2446 111),Z6781,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3292,(R Z7722 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u86 86),(R (R Z4912 u15 15) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1813,Z6014,Z1813,Z1813⟩,⟨(R Z2716 u124 124),Z7112,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5076 u86 86),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1981,Z6306,Z1981,Z1981⟩,⟨Z2891,Z7423,Z2891,Z2891⟩⟩,⟨⟨Z517,(R Z4183 u86 86),Z517,Z517⟩,⟨Z1381,(R (R Z5380 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u111 Z2233 111),Z6534,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3036 121),Z7601,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4508,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5693,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u112 Z2495 112),(R Z6838 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3352,(R Z7775 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4956 u15 15) u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z6078,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z7169 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5137 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2021 111),Z6370,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2911,Z7448,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z551 4),Z4296,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),Z5456,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2321 u47 47),Z6570,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7648,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4559 u42 42) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1607 32),(R (R Z5755 u42 42) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2577,Z6906,Z2577,Z2577⟩,⟨Z3415,(R Z7822 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R Z4997 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6145,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z7238,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4083 u15 15) u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R Z5170 u86 86),Z1305,Z1305⟩,⟨Z2068,Z6425,Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R Z7485 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4348,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,Z5526,Z1470,Z1470⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6654,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3206,(R Z7687 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z748,(R (R Z4586 u42 42) u106 106),Z748,Z748⟩,⟨(R u1 Z1663 1),(R (R Z5784 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6971,Z2635,Z2635⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,Z4702,Z875,Z875⟩,⟨(R Z1763 u106 106),Z5962,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2679,Z7075,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z188 1),Z3826,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u23 Z1135 23),(R Z5034 u15 15),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1962,Z6250,Z1962,Z1962⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7344,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R (R Z5353 u42 42) u106 106),Z1349,Z1349⟩,⟨(R Z2215 u47 47),Z6493,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7556 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z639,Z4415,Z639,Z639⟩,⟨(R u32 Z1513 32),Z5654,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6798,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7728,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,(R (R Z4920 u15 15) u86 86),Z941,Z941⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z7122,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3868,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5084 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2000,Z6318,Z2000,Z2000⟩,⟨Z2897,Z7429,Z2897,Z2897⟩⟩,⟨⟨Z526,Z4254,Z526,Z526⟩,⟨Z1389,Z5403,Z1389,Z1389⟩,⟨Z2242,Z6542,Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z7626 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4520,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1566,(R (R Z5708 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u112 Z2500 112),(R Z6862 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3359,(R Z7790 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z4965 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z6098 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7195,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3958,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5146 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,Z6379,Z2042,Z2042⟩,⟨(R u57 Z2918 57),Z7456,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5469 u42 42) u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2346,(R Z6598 u64 64),Z2346,Z2346⟩,⟨Z3158,Z7656,Z3158,Z3158⟩⟩,⟨⟨Z734,(R (R Z4567 u42 42) u106 106),Z734,Z734⟩,⟨(R u32 Z1612 32),(R (R Z5760 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2598,(R Z6931 u64 64),Z2598,Z2598⟩,⟨Z3422,(R Z7836 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R (R Z5002 u15 15) u42 42) u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u117 Z1911 117),Z6162,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2780 117),Z7246,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4092 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R Z5186 u86 86),Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z6446 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2939 121),Z7501,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨Z1476,Z5534,Z1476,Z1476⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6674,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3211,Z7695,Z3211,Z3211⟩⟩,⟨⟨Z752,Z4600,Z752,Z752⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6981 u64 64),Z2648,Z2648⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z887,Z4714,Z887,Z887⟩,⟨Z1771,Z5982,Z1771,Z1771⟩,⟨Z2693,Z7084,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u23 Z1146 23),(R Z5046 u15 15),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1969,Z6266,Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R Z7361 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4166 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1364,(R (R Z5363 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u111 Z2221 111),Z6509,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7576,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4473 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1533,(R (R Z5666 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2486 111) 112),Z6820,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3323,Z7736,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),(R Z4941 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1827 4),Z6054,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7129,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3876,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5101 u86 86),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u111 Z2005 111),Z6334,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2903,Z7435,Z2903,Z2903⟩⟩,⟨⟨Z538,Z4266,Z538,Z538⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨(R u112 Z2275 112),Z6550,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7637,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4538,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,(R (R Z5715 u42 42) u106 106),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7802 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3726,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),(R Z4973 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z6110,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7204,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4058 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u48 48),(R Z6398 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2926 57),Z7468,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4314,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5486,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6614,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3179 u64 64),Z7663,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4571 u42 42) u106 106),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1620 32),(R (R Z5767 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2607,Z6940,Z2607,Z2607⟩,⟨Z3430,(R Z7848 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3783,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1081,(R Z5010 u15 15),Z1081,Z1081⟩,⟨Z1919,Z6178,Z1919,Z1919⟩,⟨(R u117 Z2785 117),(R Z7271 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4108 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5313,Z1328,Z1328⟩,⟨(R u57 Z2102 57),Z6457,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z7510,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4374,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1496,(R (R Z5543 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z6698 u64 64),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7699,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4616,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨Z2660,(R Z7000 u64 64),Z2660,Z2660⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3534,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),Z4648,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1738 u42 42),Z5855,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),Z3795,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1097,(R (R (R Z5017 u15 15) u42 42) u106 106),Z1097,Z1097⟩,⟨Z1935,Z6206,Z1935,Z1935⟩,⟨(R u53 Z2809 53),(R Z7286 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4126 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5329,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7520,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u78 Z629 78),Z4390,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1501 32),(R (R Z5550 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2442 111),(R Z6730 u64 64),(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R u111 Z3256 111),(R Z7711 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R (R Z4909 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1796,Z6002,Z1796,Z1796⟩,⟨(R Z2713 u124 124),Z7107,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5053 u15 15),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1975,Z6294,Z1975,Z1975⟩,⟨(R Z2881 u64 64),Z7404,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,(R Z4176 u86 86),Z493,Z493⟩,⟨Z1374,(R (R Z5376 u42 42) u106 106),Z1374,Z1374⟩,⟨(R u111 Z2228 111),(R Z6529 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3013 57),(R Z7587 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4491,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1554 32),Z5672,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2491 112),Z6829,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3339,(R Z7762 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4950 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z6070,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z7146,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3881,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1235,(R Z5130 u86 86),Z1235,Z1235⟩,⟨(R u111 Z2012 111),Z6358,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2908,(R Z7443 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z545,Z4280,Z545,Z545⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5444 u42 42) u106 106),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R Z2316 u47 47),(R Z6565 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7644,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4556 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1602 u96 96),Z5741,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6902,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R Z7814 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R Z4993 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z6130,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z7231,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4080 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R Z5163 u86 86),Z1299,Z1299⟩,⟨(R u112 Z2064 112),Z6414,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2931 121),(R Z7478 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4334,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨(R u78 Z2383 78),Z6638,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3199,(R Z7681 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z745,(R (R Z4582 u42 42) u106 106),Z745,Z745⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5779 u42 42) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,Z6965,Z2613,Z2613⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4686,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),Z5868,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2674 60),Z7038,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1130 23),(R Z5027 u15 15),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7332,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4136 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z5338,Z1340,Z1340⟩,⟨Z2198,(R Z6490 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z7533,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4406,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1507,Z5583,Z1507,Z1507⟩,⟨(R u111 Z2447 111),Z6782,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u112 Z3293 112),Z7723,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4916 u15 15) u86 86),Z917,Z917⟩,⟨Z1814,Z6022,Z1814,Z1814⟩,⟨(R Z2717 u124 124),(R Z7117 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3861,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5077 u86 86),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1984,Z6309,Z1984,Z1984⟩,⟨Z2893,Z7424,Z2893,Z2893⟩⟩,⟨⟨(R Z518 u15 15),(R Z4184 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1384,(R (R Z5381 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u111 Z2234 111),Z6537,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3037 121),(R Z7604 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4512,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1560 32),Z5694,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2497 112),Z6839,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3353,Z7780,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4957 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z6082,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R Z7172 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2026,Z6374,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z7452 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4297,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5460,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u111 Z2322 111),Z6577,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4560 u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1608 32),(R (R Z5756 u42 42) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6910,Z2581,Z2581⟩,⟨Z3417,(R Z7826 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R Z4998 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6146,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z7241,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R Z5171 u86 86),Z1310,Z1310⟩,⟨(R u112 Z2070 112),Z6426,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2936 121),(R Z7488 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4350,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z5528,Z1471,Z1471⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6658,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3207,Z7688,Z3207,Z3207⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4587 u42 42) u106 106),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1689 65),(R (R Z5785 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6972,Z2639,Z2639⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z4704,Z877,Z877⟩,⟨(R Z1764 u106 106),Z5966,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2681 60),Z7076,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u23 Z1137 23),(R Z5035 u15 15),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1963,Z6253,Z1963,Z1963⟩,⟨(R u117 Z2833 117),Z7347,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,(R (R (R Z4152 u42 42) u86 86) u106 106),Z436,Z436⟩,⟨Z1355,Z5355,Z1355,Z1355⟩,⟨(R u111 Z2216 111),Z6494,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2999,(R Z7566 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨(R u32 Z1515 32),Z5661,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R u111 Z2483 111) 112),Z6800,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3317,(R Z7729 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,(R Z4937 u15 15),Z952,Z952⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z7123,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3873,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1198,(R Z5086 u86 86),Z1198,Z1198⟩,⟨(R Z2001 u47 47),Z6322,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2899,Z7430,Z2899,Z2899⟩⟩,⟨⟨Z529,Z4256,Z529,Z529⟩,⟨Z1390,Z5404,Z1390,Z1390⟩,⟨(R u60 Z2250 60),Z6545,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 Z3041 121),Z7633,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4524,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u23 Z1568 23),(R (R Z5711 u42 42) u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u112 Z2506 112),(R Z6873 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3372,(R Z7793 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R Z4967 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z6100 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7196,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,Z6382,Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z7457,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4308,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1422,(R (R Z5471 u42 42) u106 106),Z1422,Z1422⟩,⟨Z2348,Z6602,Z2348,Z2348⟩,⟨Z3176,Z7658,Z3176,Z3176⟩⟩,⟨⟨Z736,(R (R Z4568 u42 42) u106 106),Z736,Z736⟩,⟨(R u32 Z1614 32),(R (R Z5762 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2600,Z6934,Z2600,Z2600⟩,⟨Z3424,(R Z7839 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5004 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z6166 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),(R Z7247 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,(R Z4098 u15 15),Z384,Z384⟩,⟨Z1322,(R Z5188 u86 86),Z1322,Z1322⟩,⟨Z2079,Z6450,Z2079,Z2079⟩,⟨(R u121 Z2941 121),Z7504,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,Z4364,Z619,Z619⟩,⟨Z1484,Z5536,Z1484,Z1484⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6682,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7696 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6983,Z2649,Z2649⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,Z4730,Z888,Z888⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨Z2698,Z7087,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u23 Z1151 23),(R Z5047 u15 15),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1971,Z6274,Z1971,Z1971⟩,⟨(R u117 Z2844 117),(R Z7369 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4170 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1367,Z5367,Z1367,Z1367⟩,⟨(R u111 Z2222 111),Z6510,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7577 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4474 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1536 78),(R (R Z5667 u42 42) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6821,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,(R (R (R Z4942 u15 15) u42 42) u106 106),Z967,Z967⟩,⟨(R u4 Z1828 4),Z6058,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7131,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R (R Z5105 u42 42) u86 86) u106 106),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨Z2904,Z7437,Z2904,Z2904⟩⟩,⟨⟨Z540,Z4272,Z540,Z540⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),Z6553,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7638,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4540,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1595,(R (R Z5716 u42 42) u106 106),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6886,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,Z7806,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4975 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7205,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4064 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u48 48),Z6402,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z7469,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4326,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5487,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2376 112),Z6622,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3180 u64 64),(R Z7666 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4572 u42 42) u106 106),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1623 32),(R (R Z5774 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2608,(R Z6945 u64 64),Z2608,Z2608⟩,⟨Z3441,(R Z7851 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R (R (R Z5012 u15 15) u42 42) u106 106),Z1087,Z1087⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z7273,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4114 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R (R Z5317 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u121 Z2121 121),Z6458,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z7511 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4378,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1497,(R (R Z5545 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z6710 u64 64),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨(R Z3237 u47 47),Z7700,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4620,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1718,Z5833,Z1718,Z1718⟩,⟨Z2661,Z7005,Z2661,Z2661⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30792 ok30792)
