import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s16804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8322416716) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 720658405899026452) (lf 26941055082509) (lf 26941055082509)) (lf 53332690018337) (lf 94567060471852)) (node (node (lf 1384601) (lf 1130525561790906382) (lf 1384601) (lf 1384601)) (node (lf 1405154423445192728) (lf 8191183113528157863958) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 7584194661) (lf 102263037575175)) (node (node (lf 84023517546404981246148614) (lf 1044959919260631078) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973286981) (lf 8560289137286418513952) (lf 5973286981) (lf 5973286981)) (lf 2056379) (lf 1026915279751790636)) (node (node (lf 12013887651) (lf 7674638245168773726220) (lf 12013887651) (lf 12013887651)) (node (lf 14765719748) (lf 999917877283504216) (lf 14765719748) (lf 14765719748)) (lf 3547567) (lf 119858847809626))) (node (node (node (lf 1204359) (lf 119855089713242) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 936836688792256532) (lf 26941189316623) (lf 26941189316623)) (lf 107598678076773038304280644) (lf 12080701494)) (node (node (lf 1155085) (lf 1022413882503069718) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 8560289131788860375062) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1958119) (lf 117656804655190)) (node (node (lf 12416393367) (lf 127558583386172) (lf 12416393367) (lf 12416393367)) (node (lf 6107537483) (lf 8560081975002093977638) (lf 6107537483) (lf 6107537483)) (lf 3211529) (lf 94566456623148)) (node (node (lf 1368103) (lf 1044913185855012878) (lf 1368103) (lf 1368103)) (lf 9076798002144061472918) (lf 3473755) (lf 12080611440))) (node (node (node (lf 1613957) (lf 126452293828710) (lf 1613957) (lf 1613957)) (node (lf 8781505959233624260750) (lf 114361960628244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076870068535266394278) (lf 12080627717)) (node (node (lf 5435957263) (lf 1022435873004388378) (lf 5435957263) (lf 5435957263)) (node (lf 1515697) (lf 999903581216423962) (lf 1515697) (lf 1515697)) (lf 2023651) (lf 125353251864672)) (node (node (lf 14832328845) (lf 1022439175700070488) (lf 14832328845) (lf 14832328845)) (node (lf 13624729743) (lf 8191183127821809025072) (lf 13624729743) (lf 13624729743)) (lf 3326229) (lf 981880384600621102)) (node (node (lf 7046766631) (lf 7674539167076483022862) (lf 7046766631) (lf 7046766631)) (lf 104576584825607806998102042) (lf 3285391) (lf 126452293746742))) (node (node (node (lf 598033) (lf 1022435872064864268) (lf 598033) (lf 598033)) (node (lf 3691405331) (lf 6789122477532624715798) (lf 3691405331) (lf 3691405331)) (lf 109412288176133264657432618) (lf 9060728886)) (node (node (lf 7674638256168252850316) (lf 1022413883442593828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 56630687899719) (lf 104464342548512) (lf 56630687899719) (lf 56630687899719)) (lf 2023639) (lf 126452897906790)) (node (node (lf 6375530511) (lf 5903633720499123699724) (lf 6375530511) (lf 6375530511)) (node (lf 6107619411) (lf 1044939579503476792) (lf 6107619411) (lf 6107619411)) (lf 3244337) (lf 981886985428484154)) (node (node (lf 15637881001) (lf 7969786151448175050766) (lf 15637881001) (lf 15637881001)) (lf 53332690034775) (lf 3539325) (lf 1026922978078392378)))) (node (node (node (node (lf 548871) (lf 981902374027870294) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 104463671148564) (lf 95119232770189) (lf 95119232770189)) (lf 53332555735073) (lf 94566926483500)) (node (node (lf 1138699) (lf 124806381305876) (lf 1138699) (lf 1138699)) (node (lf 12416622745) (lf 882809990636142614) (lf 12416622745) (lf 12416622745)) (lf 8389501029) (lf 9060483148)) (node (node (lf 117657878806662) (lf 1022424879364341808) (lf 117657878806662) (lf 117657878806662)) (node (lf 7047159881) (lf 8560036937906308562980) (lf 7047159881) (lf 7047159881)) (lf 14020088513050138345532) (lf 8412679162496524402732)) (node (node (lf 10773348921001831055364) (lf 7674674273965792755724) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103367511432038939215151126) (lf 8191327260602071187536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162439) (lf 119858848055386))) (node (node (node (lf 1335435) (lf 1035947768579670106) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 104464745021460) (lf 105015240155303) (lf 105015240155303)) (lf 128108474179749) (lf 119858847760389)) (node (node (lf 11611021453) (lf 1022425977131155478) (lf 11611021453) (lf 11611021453)) (node (lf 1126004372998013082) (lf 7674566195271317061658) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13577312605488510992464) (lf 117656670666838)) (node (node (lf 972878685320454294) (lf 124809469476958) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14698504387) (lf 1044926379994873894) (lf 14698504387) (lf 14698504387)) (lf 3326217) (lf 98967724359726)) (node (node (lf 56628540203047) (lf 6493929531958414721038) (lf 56628540203047) (lf 56628540203047)) (lf 1549291054346862616) (lf 3375457) (lf 102262903357494))) (node (node (node (lf 319495) (lf 1022399588180606988) (lf 319495) (lf 319495)) (node (lf 62125695672337) (lf 999913472794427412) (lf 62125695672337) (lf 62125695672337)) (lf 62129454243941) (lf 8926101558)) (node (node (lf 3288604689) (lf 792721501991600160) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 8191102054232423186464) (lf 4765294659) (lf 4765294659)) (lf 2056371) (lf 9060614240)) (node (node (lf 14765260954) (lf 5903597691702104670220) (lf 14765260954) (lf 14765260954)) (node (lf 1071978771065159878) (lf 999903582692818992) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3522847) (lf 95665968119854)) (node (node (lf 3825606697) (lf 6789122473134578204686) (lf 3825606697) (lf 3825606697)) (lf 9224371956933029675210) (lf 3482023) (lf 1035930175722324026))) (node (node (node (lf 79791760605869320014184452) (lf 1130488178395004942) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 8117288050842128351254) (lf 12550824099) (lf 12550824099)) (lf 1941707) (lf 102263507648570)) (node (node (lf 10403111059) (lf 1022425978070679588) (lf 10403111059) (lf 10403111059)) (node (lf 13490512067) (lf 999903581619077152) (lf 13490512067) (lf 13490512067)) (lf 2023609) (lf 9060712560)) (node (node (lf 1318945) (lf 8191029985643268849676) (lf 1318945) (lf 1318945)) (node (lf 1728659) (lf 8191291218610912624696) (lf 1728659) (lf 1728659)) (lf 3211577) (lf 102266662010938)) (node (node (lf 3959791659) (lf 8191183109130111352846) (lf 3959791659) (lf 3959791659)) (lf 6510338135) (lf 3441023) (lf 102262903799866)))) (node (node (node (node (lf 286739) (lf 117655261151318) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 936833390257324052) (lf 130303739076749) (lf 130303739076749)) (lf 12986944728738600452128) (lf 963865986695086126)) (node (node (lf 10403029131) (lf 124807723646996) (lf 10403029131) (lf 10403029131)) (node (lf 1515689) (lf 999903580947988502) (lf 1515689) (lf 1515689)) (lf 15906668716) (lf 9060614220)) (node (node (lf 5972893719) (lf 1044959919931719728) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 8560081973902582349860) (lf 15638012103) (lf 15638012103)) (lf 1720444884832141406) (lf 1026915279752134700)) (node (node (lf 99517413531813) (lf 999903580276899852) (lf 99517413531813) (lf 99517413531813)) (lf 135804653084887) (lf 3457357) (lf 12080611424))) (node (node (node (lf 1597603) (lf 126451354222688) (lf 1597603) (lf 1597603)) (node (lf 105015105904783) (lf 936845484885409812) (lf 105015105904783) (lf 105015105904783)) (lf 1044961022799544484) (lf 12080381959)) (node (node (lf 3154239499) (lf 1044959918186889238) (lf 3154239499) (lf 3154239499)) (node (lf 173726931304492) (lf 855780696558796826) (lf 173726931304492) (lf 173726931304492)) (lf 974965) (lf 119855693693018)) (node (node (lf 12550627475) (lf 1022435875822960708) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939109294114947140) (lf 1044939578295517222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3293453) (lf 981880382318805038)) (node (node (lf 8486285992611741450374) (lf 7674521152677973508110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564384921) (lf 3391845) (lf 119853210615862))) (node (node (node (lf 1368199) (lf 1022408384273760268) (lf 1368199) (lf 1368199)) (node (lf 11216124826914660876304) (lf 1044956066809085972) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15638241449) (lf 8926265398)) (node (node (lf 10805715087) (lf 124807321747488) (lf 10805715087) (lf 10805715087)) (node (lf 11953832472922519257092) (lf 7969786161343779700768) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1126035161941164210) (lf 8926511200)) (node (node (lf 2214813711) (lf 8190993956846249820172) (lf 2214813711) (lf 2214813711)) (node (lf 1071978771065127054) (lf 8117540266714912718896) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3195173) (lf 95665834033198)) (node (node (lf 11879653543) (lf 8117288046444081840142) (lf 11879653543) (lf 11879653543)) (lf 9224371956382669815962) (lf 3187075) (lf 981886979791339578))) (node (node (node (lf 1646727) (lf 1022408384407977998) (lf 1646727) (lf 1646727)) (node (lf 101167217918116) (lf 8191102048734865047574) (lf 101167217918116) (lf 101167217918116)) (lf 1958091) (lf 1035930177802911802)) (node (node (lf 14161240211) (lf 1022418281623388198) (lf 14161240211) (lf 14161240211)) (node (lf 15503909063) (lf 8560181050895361425440) (lf 15503909063) (lf 15503909063)) (lf 1777849) (lf 783720900679024684)) (node (node (lf 1319065) (lf 7231862344203410636812) (lf 1319065) (lf 1319065)) (node (lf 14698569923) (lf 8191345261806441168952) (lf 14698569923) (lf 14698569923)) (lf 3359035) (lf 125356405981260)) (node (node (lf 12550774955) (lf 936853185627815950) (lf 12550774955) (lf 12550774955)) (lf 8523604059) (lf 9060728837) (lf 117656200593484)))) (node (node (node (node (lf 1204357) (lf 117656066588758) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 828750296124751892) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1892579) (lf 95666572230702)) (node (node (lf 11476787339) (lf 127558583386132) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446281258) (lf 8117504223624242528278) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 7584210991) (lf 9060728908)) (node (node (lf 3825475609) (lf 1044959920468590648) (lf 3825475609) (lf 3825475609)) (node (lf 14564335817) (lf 999889283538452516) (lf 14564335817) (lf 14564335817)) (lf 3416479) (lf 1026915281362780204)) (node (node (lf 6641602578041397330052) (lf 78069352267790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9076798002144061571270) (lf 3277145) (lf 125356406194276))) (node (node (node (lf 303109) (lf 8456732768) (lf 303109) (lf 303109)) (node (lf 8781505959783715651750) (lf 104465953128468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 108203214782563297027211302) (lf 126455917895782)) (node (node (lf 1187857) (lf 124804905009178) (lf 1187857) (lf 1187857)) (node (lf 1564857) (lf 8560117997202043240474) (lf 1564857) (lf 1564857)) (lf 974899) (lf 119855693922394)) (node (node (lf 14698373275) (lf 1044959921408114758) (lf 14698373275) (lf 14698373275)) (node (lf 14966988999) (lf 8191291208715307974694) (lf 14966988999) (lf 14966988999)) (lf 3195157) (lf 963865984212058158)) (node (node (lf 1384489) (lf 5903651735997144842254) (lf 1384489) (lf 1384489)) (lf 104576584825608357357961290) (lf 3457383) (lf 8322285622))) (node (node (node (lf 335879) (lf 124807321583628) (lf 335879) (lf 335879)) (node (lf 11879686313) (lf 855768601662275606) (lf 11879686313) (lf 11879686313)) (lf 892971) (lf 9060614198)) (node (node (lf 11879456909) (lf 1022435873407041568) (lf 11879456909) (lf 11879456909)) (node (lf 15369543875) (lf 7674674284960909033504) (lf 15369543875) (lf 15369543875)) (lf 8523800631) (lf 1035953267681312868)) (node (node (lf 6375612431) (lf 792710503452540940) (lf 6375612431) (lf 6375612431)) (node (lf 62128917192781) (lf 936849882932019256) (lf 62128917192781) (lf 62128917192781)) (lf 3260711) (lf 12080382006)) (node (node (lf 12416524453) (lf 855775198195269646) (lf 12416524453) (lf 12416524453)) (lf 68725718605901) (lf 3416479) (lf 102262098362426))) (node (node (node (lf 1646725) (lf 1022424877082640398) (lf 1646725) (lf 1646725)) (node (lf 12349513892) (lf 8117360108436166410262) (lf 12349513892) (lf 12349513892)) (lf 2056363) (lf 102262903357445)) (node (node (lf 151734215417860) (lf 1022425978204897318) (lf 151734215417860) (lf 151734215417860)) (node (lf 5436416071) (lf 8560226086891635212320) (lf 5436416071) (lf 5436416071)) (lf 1040507) (lf 98967590010924)) (node (node (lf 11208532131) (lf 8191102043237306908684) (lf 11208532131) (lf 11208532131)) (node (lf 14832836805) (lf 972891874627551292) (lf 14832836805) (lf 14832836805)) (lf 3522875) (lf 12080627788)) (node (node (lf 12550758539) (lf 8117504219226196017166) (lf 12550758539) (lf 12550758539)) (lf 53332690051161) (lf 963864887183458348) (lf 7516979276))))) (node (node (node (node (node (lf 90119) (lf 8456634444) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 747680004065902612) (lf 33538393350157) (lf 33538393350157)) (lf 53332689952801) (lf 1026915281966759980)) (node (node (lf 1646745) (lf 1044959917650018318) (lf 1646745) (lf 1646745)) (node (lf 1405154423445192728) (lf 8560117995003019984918) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 8389533805) (lf 117656670355532)) (node (node (lf 83573018345606) (lf 1022418282294476848) (lf 83573018345606) (lf 83573018345606)) (node (lf 7047028805) (lf 6789149506826970382372) (lf 7047028805) (lf 7047028805)) (lf 14020088513050675347548) (lf 94565516623916)) (node (node (lf 8338730055520019054755) (lf 8191147079233580695564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1761367) (lf 1044957172092174430) (lf 1761367) (lf 1761367)) (lf 3178821) (lf 1026940573888315482))) (node (node (node (lf 1335431) (lf 119855223930970) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 972865486348091412) (lf 25841409253391) (lf 25841409253391)) (lf 107598678076773038304280612) (lf 12080685132)) (node (node (lf 9887652990688889487364) (lf 1022418280549646358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911276699) (lf 6789122479731647971354) (lf 105015911276699) (lf 105015911276699)) (lf 16040911023) (lf 1035945571099918422)) (node (node (lf 14563877015) (lf 124807724646468) (lf 14563877015) (lf 14563877015)) (node (lf 1663171) (lf 8191183122324250886182) (lf 1663171) (lf 1663171)) (lf 3227913) (lf 98967724064814)) (node (node (lf 30239724216359) (lf 5682272792713718054926) (lf 30239724216359) (lf 30239724216359)) (lf 9076798001593970114710) (lf 3490139) (lf 12080627824))) (node (node (node (lf 1105927) (lf 8456732784) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 122058542137364) (lf 1450033) (lf 1450033)) (lf 9076843046387410583718) (lf 12080685182)) (node (node (lf 2214731789) (lf 1130525562596212762) (lf 2214731789) (lf 2214731789)) (node (lf 1515681) (lf 1044939577490210842) (lf 1515681) (lf 1515681)) (lf 2023635) (lf 125353386082400)) (node (node (lf 14832377997) (lf 1044959922616074328) (lf 14832377997) (lf 14832377997)) (node (lf 16040845511) (lf 8560118009296671146032) (lf 16040845511) (lf 16040845511)) (lf 3162391) (lf 981880384734838830)) (node (node (lf 3288670245) (lf 8191048001141289992206) (lf 3288670245) (lf 3288670245)) (lf 122610379350227) (lf 3375473) (lf 8322416694))) (node (node (node (lf 335897) (lf 1022439170599796748) (lf 335897) (lf 335897)) (node (lf 12550840499) (lf 720658407778156566) (lf 12550840499) (lf 12550840499)) (lf 1958125) (lf 102263507484730)) (node (node (lf 1204243) (lf 1022418281489170468) (lf 1204243) (lf 1204243)) (node (lf 56630687883331) (lf 936836688792485920) (lf 56630687883331) (lf 56630687883331)) (lf 16577781975) (lf 126452763705446)) (node (node (lf 1288081172622163990) (lf 6051207673089068548108) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1761491) (lf 8191237175415384080440) (lf 1761491) (lf 1761491)) (lf 3260721) (lf 102266661765178)) (node (node (lf 8560118009301034123428) (lf 8191147080333092323342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69825498701915) (lf 3359103) (lf 1035930176393625658)))) (node (node (node (node (lf 155659) (lf 981902374833176662) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 936831191234035732) (lf 97318390243469) (lf 97318390243469)) (lf 53332287299617) (lf 94566926499884)) (node (node (lf 1006739467) (lf 124806918242324) (lf 1006739467) (lf 1006739467)) (node (lf 1515701) (lf 936853186164686870) (lf 1515701) (lf 1515701)) (lf 8389501005) (lf 125353251864652)) (node (node (lf 1677910037) (lf 1022431476434206768) (lf 1677910037) (lf 1677910037)) (node (lf 13490512069) (lf 6789194542823244169252) (lf 13490512069) (lf 13490512069)) (lf 114852565098911132447113276) (lf 963864886579478572)) (node (node (lf 125905424130211) (lf 8191183108030599725068) (lf 125905424130211) (lf 125905424130211)) (node (lf 103367511432038389123694614) (lf 8191345275000580702288) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293511) (lf 125356405981280))) (node (node (node (lf 1597579) (lf 119855089844314) (lf 1597579) (lf 1597579)) (node (lf 97318524477583) (lf 999890383049900052) (lf 97318524477583) (lf 97318524477583)) (lf 130307497435301) (lf 119858848112730)) (node (node (lf 774698310208405636) (lf 1022435872735952918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126002723126591642) (lf 8191075029336124031002) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13577312605488510992432) (lf 117656804884566)) (node (node (lf 1269787) (lf 127558584090728) (lf 1269787) (lf 1269787)) (node (lf 14698504331) (lf 936853187238428710) (lf 14698504331) (lf 14698504331)) (lf 3195149) (lf 98967724458030)) (node (node (lf 88858040197222780681601030) (lf 6789077437138304417806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14564384969) (lf 3408225) (lf 7516815414))) (node (node (node (lf 581639) (lf 1022401787203895308) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 1044949469739221012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 57731273498697) (lf 9060319286)) (node (node (lf 5436088337) (lf 1022413883174158368) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 8560036935707285307424) (lf 13356277955) (lf 13356277955)) (lf 1859795) (lf 8926494816)) (node (node (lf 14765211788) (lf 6493893502061884063756) (lf 14765211788) (lf 14765211788)) (node (lf 999913480043151502) (lf 7674737344151785357360) (lf 999913480043151502) (lf 999913480043151502)) (lf 3178785) (lf 1026916380069101614)) (node (node (lf 7046832169) (lf 720654009731645454) (lf 7046832169) (lf 7046832169)) (lf 9224371956933029675162) (lf 3359091) (lf 102262098198586))) (node (node (node (lf 1187975) (lf 1022405085873045518) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 8191075027137100775446) (lf 12550824083) (lf 12550824083)) (lf 1941675) (lf 102261024309255)) (node (node (lf 12013723795) (lf 1022431475628900388) (lf 12013723795) (lf 12013723795)) (node (lf 14430052551) (lf 7305793446681575456800) (lf 14430052551) (lf 14430052551)) (lf 16577667257) (lf 8926511216)) (node (node (lf 6509830169) (lf 7674566187574735667212) (lf 6509830169) (lf 6509830169)) (node (lf 14698602707) (lf 8560226100085774745656) (lf 14698602707) (lf 14698602707)) (lf 3227961) (lf 117659824472140)) (node (node (lf 3959808043) (lf 8560117990604973473806) (lf 3959808043) (lf 3959808043)) (lf 8523620447) (lf 3473791) (lf 102263038017594)))) (node (node (node (node (lf 548883) (lf 117656066457686) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 999883785980035092) (lf 792728653582860428) (lf 792728653582860428)) (lf 827491) (lf 95666572099630)) (node (node (lf 11476770955) (lf 124807857881108) (lf 11476770955) (lf 11476770955)) (node (lf 1515673) (lf 1044939577221775382) (lf 1515673) (lf 1515673)) (lf 1957999) (lf 8926494796)) (node (node (lf 2214797333) (lf 124806918275128) (lf 2214797333) (lf 2214797333)) (node (lf 14027399365) (lf 855785095276462116) (lf 14027399365) (lf 14027399365)) (lf 1720444884832075870) (lf 94566322274348)) (node (node (lf 125905692598437) (lf 675618010907705358) (lf 125905692598437) (lf 125905692598437)) (lf 119311441649815) (lf 3490125) (lf 12080627808))) (node (node (node (lf 7158066364012550996100) (lf 126452159529056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 990888681219162132) (lf 105015105872015) (lf 105015105872015)) (lf 1062975421309026468) (lf 12080701536)) (node (node (lf 9961448974183116652550) (lf 1022405086678351898) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819325103) (lf 8191147086930162090010) (lf 12819325103) (lf 12819325103)) (lf 958547) (lf 119855827910746)) (node (node (lf 14698111123) (lf 1022439174357893188) (lf 14698111123) (lf 14698111123)) (node (lf 100344237589254090412032012) (lf 8191246172719034187814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3326221) (lf 95663954690094)) (node (node (lf 1035920284480454790) (lf 8117243010447808053262) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1777865) (lf 3424613) (lf 119854284357686))) (node (node (node (lf 1630343) (lf 1022413881831981068) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 1044957166320730132) (lf 11879702701) (lf 11879702701)) (lf 1049465172316979368) (lf 9060483126)) (node (node (lf 11879456911) (lf 1022424878290599968) (lf 11879456911) (lf 11879456911)) (node (lf 11953940559313576148996) (lf 8117360113933724549152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566565) (lf 8456503303)) (node (node (lf 6375612443) (lf 675616911396077580) (lf 6375612443) (lf 6375612443)) (node (lf 1071978770662473870) (lf 8191327243009885143088) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3227941) (lf 95665968250926)) (node (node (lf 12416524455) (lf 8191075022739054264334) (lf 12416524455) (lf 12416524455)) (lf 1810525) (lf 3219847) (lf 8486484160886587736122))) (node (node (node (lf 1187973) (lf 1022413881966198798) (lf 1187973) (lf 1187973)) (node (lf 12349513906) (lf 6789194535126662774806) (lf 12349513906) (lf 12349513906)) (lf 1958059) (lf 1035930177937129530)) (node (node (lf 945853788618670227) (lf 124805710315558) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8486466154191170060422) (lf 7969930276531855818784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638143161) (lf 98967589666860)) (node (node (lf 1319057) (lf 7305649320498383061004) (lf 1319057) (lf 1319057)) (node (lf 14698569875) (lf 8560280143281303289912) (lf 14698569875) (lf 14698569875)) (lf 3391803) (lf 126455917625420)) (node (node (lf 12550791339) (lf 972881982646845454) (lf 12550791339) (lf 12550791339)) (lf 8523604055) (lf 98967589584903) (lf 119853210615884)))) (node (node (node (node (lf 1335429) (lf 117656200806486) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 87964957016084) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1859779) (lf 95666572329006)) (node (node (lf 13624270987) (lf 1022405086409916438) (lf 13624270987) (lf 13624270987)) (node (lf 11585104750433446281242) (lf 8191291199919214952470) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8523735143) (lf 981902375437156438)) (node (node (lf 5972959257) (lf 15235268668) (lf 5972959257) (lf 5972959257)) (node (lf 15638077641) (lf 999903581887512612) (lf 15638077641) (lf 15638077641)) (lf 3514795) (lf 1026915281496997932)) (node (node (lf 8412490009117514285188) (lf 104463134261262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8191327264458147414166) (lf 3359067) (lf 126455917707366))) (node (node (node (lf 565253) (lf 1035953266137808996) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 936849882931986452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 128108608413863) (lf 12080685168)) (node (node (lf 1140973581) (lf 124807321698330) (lf 1140973581) (lf 1140973581)) (node (lf 1564849) (lf 999883785980313626) (lf 1564849) (lf 1564849)) (lf 811091) (lf 119855089664007)) (node (node (lf 981886983751221386) (lf 1022435876628267088) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027382927) (lf 8560226090190170095654) (lf 14027382927) (lf 14027382927)) (lf 3227925) (lf 963865986091106350)) (node (node (lf 2751782949) (lf 6789095451536813932558) (lf 2751782949) (lf 2751782949)) (lf 104576584825608357357961242) (lf 3359083) (lf 8456503350))) (node (node (node (lf 598023) (lf 1022424876948422668) (lf 598023) (lf 598023)) (node (lf 11879686289) (lf 7674539171474529533974) (lf 11879686289) (lf 11879686289)) (lf 909387) (lf 8926494774)) (node (node (lf 14026940557) (lf 1130525562998865952) (lf 14026940557) (lf 14026940557)) (node (lf 15369576645) (lf 7969822190140798730272) (lf 15369576645) (lf 15369576645)) (lf 7986798647) (lf 125353251962980)) (node (node (lf 1812127759) (lf 882782497342128140) (lf 1812127759) (lf 1812127759)) (node (lf 62128917192777) (lf 936853188446388280) (lf 62128917192777) (lf 62128917192777)) (lf 3309863) (lf 12080513078)) (node (node (lf 15637749925) (lf 8191102044336818536462) (lf 15637749925) (lf 15637749925)) (lf 68725987057741) (lf 3441021) (lf 102262903668794))) (node (node (node (lf 1253521) (lf 1022425976594284558) (lf 1253521) (lf 1253521)) (node (lf 31339772698647) (lf 8191147084731138834454) (lf 31339772698647) (lf 31339772698647)) (lf 1663147) (lf 102263507877946)) (node (node (lf 5838675991) (lf 1022431475763118118) (lf 5838675991) (lf 5838675991)) (node (lf 5973286983) (lf 8117540257918819696672) (lf 5973286983) (lf 5973286983)) (lf 1007707) (lf 98967590141996)) (node (node (lf 12013838499) (lf 8560036924712169029644) (lf 12013838499) (lf 12013838499)) (node (lf 14765719762) (lf 999913472794427452) (lf 14765719762) (lf 14765719762)) (lf 3195197) (lf 981902378591273046)) (node (node (lf 1417261) (lf 8191291195521168441358) (lf 1417261) (lf 1417261)) (lf 53332690051153) (lf 981879285692973100) (lf 8322285644))))) (node (node (node (node (node (lf 155655) (lf 8456732748) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 792716001010696212) (lf 33538124849165) (lf 33538124849165)) (lf 53332555800657) (lf 94566926385196)) (node (node (lf 1646761) (lf 124805307432980) (lf 1646761) (lf 1646761)) (node (lf 171527639466008) (lf 104463671459862) (lf 171527639466008) (lf 171527639466008)) (lf 7584194637) (lf 119855827861580)) (node (node (lf 963853893275631750) (lf 124806381404208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973352521) (lf 855775199671664676) (lf 5973352521) (lf 5973352521)) (lf 14020088513050675347516) (lf 8486340038001930223660)) (node (node (lf 1351717) (lf 8560081960708442816524) (lf 1351717) (lf 1351717)) (node (lf 48934106488855) (lf 8117504250012521594950) (lf 48934106488855) (lf 48934106488855)) (lf 3227973) (lf 119858847940698))) (node (node (node (lf 1597575) (lf 1026940569324912730) (lf 1597575) (lf 1597575)) (node (lf 11142328842871013457958) (lf 999887084514967572) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 130307766132933) (lf 12080218119)) (node (node (lf 9887797105876965343236) (lf 124804636573718) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1126004372998078634) (lf 720660606801412122) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1958063) (lf 117656670568534)) (node (node (lf 14563942553) (lf 124808529952848) (lf 14563942553) (lf 14563942553)) (node (lf 1794251) (lf 8560118003799113007142) (lf 1794251) (lf 1794251)) (lf 3260681) (lf 981883686490947630)) (node (node (lf 56628003282983) (lf 5903633721598635327502) (lf 56628003282983) (lf 56628003282983)) (lf 1777753) (lf 3539291) (lf 12080627836))) (node (node (node (lf 122887) (lf 1022395190134030348) (lf 122887) (lf 122887)) (node (lf 62125695688749) (lf 127556100358164) (lf 62125695688749) (lf 62125695688749)) (lf 9076870067985174806694) (lf 12080627719)) (node (node (lf 3288473613) (lf 1022407286104293408) (lf 3288473613) (lf 3288473613)) (node (lf 1450145) (lf 8191093047033168429088) (lf 1450145) (lf 1450145)) (lf 2023603) (lf 126450683084805)) (node (node (lf 10738679948) (lf 639588114242846732) (lf 10738679948) (lf 10738679948)) (node (lf 14966907023) (lf 104465416290352) (lf 14966907023) (lf 14966907023)) (lf 3326231) (lf 95665028595758)) (node (node (lf 3825541157) (lf 6125039686479826386958) (lf 3825541157) (lf 3825541157)) (lf 122610379350171) (lf 3408241) (lf 8456634422))) (node (node (node (lf 598041) (lf 1044959917515800588) (lf 598041) (lf 598041)) (node (lf 12148170915) (lf 855771900197208086) (lf 12148170915) (lf 12148170915)) (lf 1941731) (lf 102263641702458)) (node (node (lf 1543675923) (lf 124805576097828) (lf 1543675923) (lf 1543675923)) (node (lf 12027664485213765386246) (lf 972865486348320800) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2023657) (lf 126452897923174)) (node (node (lf 1288081172622131214) (lf 6493929530858903093260) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1794259) (lf 7674737348549831868472) (lf 1794259) (lf 1794259)) (lf 3309873) (lf 1035930180957028410)) (node (node (lf 1400875) (lf 8560081961807954444302) (lf 1400875) (lf 1400875)) (lf 6510338139) (lf 3383707) (lf 1035930177198932026)))) (node (node (node (node (lf 286731) (lf 981902374967394390) (lf 286731) (lf 286731)) (node (lf 130304007577765) (lf 999881586956746772) (lf 130304007577765) (lf 130304007577765)) (lf 12986944728738600517712) (lf 95666437718062)) (node (node (lf 1812045835) (lf 15234203668) (lf 1812045835) (lf 1812045835)) (node (lf 12416622761) (lf 972881983183716374) (lf 12416622761) (lf 12416622761)) (lf 8389500973) (lf 126452897726540)) (node (node (lf 2214797335) (lf 999895880944042032) (lf 2214797335) (lf 2214797335)) (node (lf 14027399367) (lf 855780697229885476) (lf 14027399367) (lf 14027399367)) (lf 14093884496544902529118) (lf 8412697176895033917484)) (node (node (lf 99517413499043) (lf 104463000371212) (lf 99517413499043) (lf 99517413499043)) (node (lf 122610110882003) (lf 8191345279398627213400) (lf 122610110882003) (lf 122610110882003)) (lf 3342663) (lf 126455917625440))) (node (node (node (lf 1335443) (lf 119855224062042) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 1044926379994693652) (lf 105015240155279) (lf 105015240155279)) (lf 1062977070778040516) (lf 119858847760391)) (node (node (lf 1171471) (lf 1022439171270885398) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 8191102050933888303130) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13577312605488510795824) (lf 117656670683222)) (node (node (lf 6107127819) (lf 1022425980218163268) (lf 6107127819) (lf 6107127819)) (node (lf 44535388872717) (lf 990896382766972966) (lf 44535388872717) (lf 44535388872717)) (lf 3244301) (lf 98967724474414)) (node (node (lf 88859811120682653817520134) (lf 675618013457858574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1777879) (lf 3490145) (lf 8456339510))) (node (node (node (lf 1171591) (lf 1022405085738827788) (lf 1171591) (lf 1171591)) (node (lf 91882494582086001678942224) (lf 999917870841004052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15638257893) (lf 117656670355510)) (node (node (lf 5436219409) (lf 1022418281220735008) (lf 5436219409) (lf 5436219409)) (node (lf 8338874188302428700867) (lf 855780696961450016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859763) (lf 9060712544)) (node (node (lf 14765260940) (lf 855762003921321996) (lf 14765260940) (lf 14765260940)) (node (lf 1071971074081079438) (lf 8191291214212866113584) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3211553) (lf 1026916381008625710)) (node (node (lf 7046897705) (lf 855771899660337166) (lf 7046897705) (lf 7046897705)) (lf 9224371956933029609626) (lf 3252619) (lf 963872582355566650))) (node (node (node (lf 1253511) (lf 1130491476929937422) (lf 1253511) (lf 1253511)) (node (lf 837768498751226002) (lf 8560009908611962896406) (lf 837768498751226002) (lf 837768498751226002)) (lf 1958115) (lf 102263641866298)) (node (node (lf 14161207443) (lf 1044959919126413348) (lf 14161207443) (lf 14161207443)) (node (lf 14430036163) (lf 7674728328156437577760) (lf 14430036163) (lf 14430036163)) (lf 1908953) (lf 9060728944)) (node (node (lf 6509830161) (lf 8191075021639542636556) (lf 6509830161) (lf 6509830161)) (node (lf 14430134467) (lf 8191327247407931654200) (lf 14430134467) (lf 14430134467)) (lf 3277113) (lf 119858847760460)) (node (node (lf 11745468587) (lf 104463134588942) (lf 11745468587) (lf 11745468587)) (lf 69825364451415) (lf 3506559) (lf 102263038115898)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656200675414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 1044919782924828692) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 843875) (lf 1026916381478387758)) (node (node (lf 13624254603) (lf 124808529051668) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 8191237156723686408214) (lf 1531963) (lf 1531963)) (lf 7584211047) (lf 9060712524)) (node (node (lf 3825410069) (lf 124807321944120) (lf 3825410069) (lf 3825410069)) (node (lf 14564270277) (lf 8560118002699601379364) (lf 14564270277) (lf 14564270277)) (lf 14093884496544902529118) (lf 94566456492076)) (node (node (lf 125906229469349) (lf 720654007852498958) (lf 125906229469349) (lf 125906229469349)) (lf 135804250415255) (lf 3424599) (lf 1035953270701211748))) (node (node (node (lf 106501) (lf 8322416736) (lf 106501) (lf 106501)) (node (lf 131403384938639) (lf 999895880608120852) (lf 131403384938639) (lf 131403384938639)) (lf 57731273252903) (lf 125356406251620)) (node (node (lf 11745239183) (lf 1130491477735243802) (lf 11745239183) (lf 11745239183)) (node (lf 12819316910) (lf 7674674281662374150170) (lf 12819316910) (lf 12819316910)) (lf 958515) (lf 119855693824090)) (node (node (lf 12550627467) (lf 1044959921273897028) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114947084) (lf 8560181054193896308774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3162383) (lf 95665028431918)) (node (node (lf 1035923583082487942) (lf 8191029986742780477454) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1777817) (lf 3457381) (lf 119855223881782))) (node (node (node (lf 139271) (lf 1022418279878557708) (lf 139271) (lf 139271)) (node (lf 11879702697) (lf 5903651740395191353366) (lf 11879702697) (lf 11879702697)) (lf 909421) (lf 125353251864630)) (node (node (lf 14026940559) (lf 1022425977802244128) (lf 14026940559) (lf 14026940559)) (node (lf 13490495683) (lf 8191147090228696973344) (lf 13490495683) (lf 13490495683)) (lf 8523800679) (lf 9060728928)) (node (node (lf 2214780943) (lf 720652908340871180) (lf 2214780943) (lf 2214780943)) (node (lf 1712209) (lf 8191345257408394657840) (lf 1712209) (lf 1712209)) (lf 3260709) (lf 12080218166)) (node (node (lf 15637749927) (lf 8560009904213916385294) (lf 15637749927) (lf 15637749927)) (lf 53332555817037) (lf 3375485) (lf 981886980865081402))) (node (node (node (lf 1253509) (lf 1022418280012775438) (lf 1253509) (lf 1253509)) (node (lf 101167217918116) (lf 855780696290361366) (lf 101167217918116) (lf 101167217918116)) (lf 1859787) (lf 102263507779642)) (node (node (lf 1243006692703223812) (lf 124807321796646) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1646665) (lf 8117504229121800667168) (lf 1646665) (lf 1646665)) (lf 135255501242552) (lf 98967589847084)) (node (node (lf 1335331) (lf 8191093036038052151308) (lf 1335331) (lf 1335331)) (node (lf 14832836819) (lf 8560289150480558047288) (lf 14832836819) (lf 14832836819)) (lf 3440955) (lf 12080513100)) (node (node (lf 11745452171) (lf 999903580411117582) (lf 11745452171) (lf 11745452171)) (lf 14967070935) (lf 94566926090284) (lf 119854284357708)))) (node (node (node (node (lf 1597573) (lf 117656200904790) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 104464342319124) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1859747) (lf 95666438127662)) (node (node (lf 11476885643) (lf 1022407285433204758) (lf 11476885643) (lf 11476885643)) (node (lf 11585104750433446215706) (lf 8191327228716233981974) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 7449927727) (lf 981902375571374166)) (node (node (lf 5973155865) (lf 124807723647036) (lf 5973155865) (lf 5973155865)) (node (lf 15638143177) (lf 6789194543922755797030) (lf 15638143177) (lf 15638143177)) (lf 3383707) (lf 1035922479812231212)) (node (node (lf 8412526037914533249156) (lf 936826793187508238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9076798002144061571222) (lf 3391835) (lf 126455917805670))) (node (node (node (lf 1155205) (lf 125352782200932) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651726) (lf 1044936275599491092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 131407143297191) (lf 12080685180)) (node (node (lf 2214731791) (lf 1022424877887946778) (lf 2214731791) (lf 2214731791)) (node (lf 1564833) (lf 936853186433122330) (lf 1564833) (lf 1564833)) (lf 679987) (lf 119855828140122)) (node (node (lf 10805797005) (lf 1022439175163199568) (lf 10805797005) (lf 10805797005)) (node (lf 16040845521) (lf 8191327237512327004198) (lf 16040845521) (lf 16040845521)) (lf 3277077) (lf 963865986225324078)) (node (node (lf 3288670247) (lf 693632411967373326) (lf 3288670247) (lf 3288670247)) (lf 104576584825608357357895706) (lf 3391851) (lf 125351842578486))) (node (node (node (lf 204817) (lf 1022425976460066828) (lf 204817) (lf 204817)) (node (lf 797232803100295312) (lf 8191048005539336503318) (lf 797232803100295312) (lf 797232803100295312)) (lf 909355) (lf 9060712502)) (node (node (lf 14027071633) (lf 1044959918857977888) (lf 14027071633) (lf 14027071633)) (node (lf 1026930679425286276) (lf 8191183119025716002848) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7986667575) (lf 125351842578439)) (node (node (lf 6375563287) (lf 936825693675880460) (lf 6375563287) (lf 6375563287)) (node (lf 14027391120) (lf 990896383974932536) (lf 14027391120) (lf 14027391120)) (lf 3457327) (lf 12080627766)) (node (node (lf 12416589993) (lf 855780695753490446) (lf 12416589993) (lf 12416589993)) (lf 1810651) (lf 3473789) (lf 102263037886522))) (node (node (node (lf 1384593) (lf 1022431474152505358) (lf 1384593) (lf 1384593)) (node (lf 11437512781245968695318) (lf 855785094336938006) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 9224444023323630321834) (lf 102262903357447)) (node (node (lf 5838659603) (lf 1022435873809694758) (lf 5838659603) (lf 5838659603)) (node (lf 7047028807) (lf 8191327234213792120864) (lf 7047028807) (lf 7047028807)) (lf 1007675) (lf 98967590240300)) (node (node (lf 11476983971) (lf 6789194529629104635916) (lf 11476983971) (lf 11476983971)) (node (lf 14497235140) (lf 999917870841004092) (lf 14497235140) (lf 14497235140)) (lf 3244349) (lf 117659824554070)) (node (node (lf 26941055131661) (lf 8191345238716696985614) (lf 26941055131661) (lf 26941055131661)) (lf 53332690051105) (lf 981879282806915079) (lf 8456503372))))) (node (node (node (node (node (lf 286727) (lf 981902372954128470) (lf 286727) (lf 286727)) (node (lf 97318390292645) (lf 82467398795284) (lf 97318390292645) (lf 97318390292645)) (lf 53332555800609) (lf 94565516541959)) (node (node (lf 7379454317793767374980) (lf 124805710135316) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416622761) (lf 999881586957058070) (lf 12416622761) (lf 12416622761)) (lf 7584194605) (lf 8926265420)) (node (node (lf 117657945956486) (lf 124807321878576) (lf 117657945956486) (lf 117657945956486)) (node (lf 7047094345) (lf 8191102056431446442020) (lf 7047094345) (lf 7047094345)) (lf 14020088513050675216444) (lf 1026915279751970860)) (node (node (lf 10773096719422698307588) (lf 855785093665849356) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 52232641372183) (lf 8117540284307098763344) (lf 52232641372183) (lf 52232641372183)) (lf 3342661) (lf 119858848039002))) (node (node (node (lf 1204363) (lf 1026940570264436826) (lf 1204363) (lf 1204363)) (node (lf 11142328842871013457934) (lf 1044923081459761172) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 130307766132901) (lf 12080701516)) (node (node (lf 11610988683) (lf 1022424877619511318) (lf 11610988683) (lf 11610988683)) (node (lf 1126004372998078618) (lf 855771900465643546) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129454063665) (lf 117656804786262)) (node (node (lf 14564139161) (lf 124809066823768) (lf 14564139161) (lf 14564139161)) (node (lf 1663115) (lf 999890383050080294) (lf 1663115) (lf 1663115)) (lf 3293449) (lf 98967724228654)) (node (node (lf 56628003266595) (lf 6124994650483552600078) (lf 56628003266595) (lf 56628003266595)) (lf 1549287205854838808) (lf 3318163) (lf 1035930175722176566))) (node (node (node (lf 188423) (lf 124803965157388) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 972891874627551252) (lf 62125695672361) (lf 62125695672361)) (lf 1908841) (lf 12080701566)) (node (node (lf 5435957261) (lf 1022408385615937568) (lf 5435957261) (lf 5435957261)) (node (lf 104465954111648) (lf 6789149504627947126816) (lf 104465954111648) (lf 104465954111648)) (lf 2056403) (lf 126452897726560)) (node (node (lf 120957017735308) (lf 5534662810227242549260) (lf 120957017735308) (lf 120957017735308)) (node (lf 16040648847) (lf 999895880608219184) (lf 16040648847) (lf 16040648847)) (lf 3490079) (lf 95665833902126)) (node (node (lf 7046766629) (lf 6493974567954688507918) (lf 7046766629) (lf 7046766629)) (lf 122610245066907) (lf 3457393) (lf 8456732726))) (node (node (node (lf 598057) (lf 1022399588314824718) (lf 598057) (lf 598057)) (node (lf 12148170899) (lf 7674566193072293806102) (lf 12148170899) (lf 12148170899)) (lf 2056429) (lf 981886979388424199)) (node (node (lf 1812111379) (lf 1022424878559035428) (lf 1812111379) (lf 1812111379)) (node (lf 12027736542807803314182) (lf 999887084515196960) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2023641) (lf 8926494832)) (node (node (lf 1288081172219478030) (lf 855766401967898636) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1728707) (lf 7969930289725995352120) (lf 1728707) (lf 1728707)) (lf 3424567) (lf 102266661896250)) (node (node (lf 3154485291) (lf 855785093800067086) (lf 3154485291) (lf 3154485291)) (lf 69825498701911) (lf 3408255) (lf 1035930177333149754)))) (node (node (node (node (lf 548875) (lf 1026938369496318038) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 1044917583901540372) (lf 130304007577741) (lf 130304007577741)) (lf 12986944728738600517664) (lf 95666571935790)) (node (node (lf 9597722763) (lf 15235268628) (lf 9597722763) (lf 9597722763)) (node (lf 12416622745) (lf 990896381693231126) (lf 12416622745) (lf 12416622745)) (lf 15906676909) (lf 7516815367)) (node (node (lf 3825410071) (lf 1022439173015715888) (lf 3825410071) (lf 3825410071)) (node (lf 14564270279) (lf 8191147092427720228900) (lf 14564270279) (lf 14564270279)) (lf 1720444884832141422) (lf 981879284283686956)) (node (node (lf 125905692565667) (lf 999876089398919180) (lf 125905692565667) (lf 125905692565667)) (lf 122610110881991) (lf 3375437) (lf 12080513120))) (node (node (node (lf 1597587) (lf 119855224160346) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 828759092217905172) (lf 96218744414351) (lf 96218744414351)) (lf 1062977070778040484) (lf 119858848129114)) (node (node (lf 3154255887) (lf 1130525562327777302) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860077) (lf 8560036932408750424090) (lf 68723570860077) (lf 68723570860077)) (lf 13577312604388730732592) (lf 117656804900950)) (node (node (lf 6107389979) (lf 1022431477776384068) (lf 6107389979) (lf 6107389979)) (node (lf 51132727140365) (lf 999903582021730342) (lf 51132727140365) (lf 51132727140365)) (lf 3260685) (lf 8486340039101441851438)) (node (node (lf 783718705347707014) (lf 855766402102116366) (lf 783718705347707014) (lf 783718705347707014)) (lf 14564384969) (lf 3514795) (lf 117655261069366))) (node (node (node (lf 1237127) (lf 1022407284762116108) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795094032) (lf 999920069864292372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15638241481) (lf 119855693643830)) (node (node (lf 9731956877) (lf 124805307662368) (lf 9731956877) (lf 9731956877)) (node (lf 1613893) (lf 7674638256163890004000) (lf 1613893) (lf 1613893)) (lf 1728691) (lf 8456503301)) (node (node (lf 2214813719) (lf 7674485122781442850828) (lf 2214813719) (lf 2214813719)) (node (lf 1071978771065159822) (lf 8560226095687728234544) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3244321) (lf 1035923580263383086)) (node (node (lf 11342766245) (lf 7674566188674247294990) (lf 11342766245) (lf 11342766245)) (lf 9224362949183415074970) (lf 3449251) (lf 963872583160873018))) (node (node (node (lf 1384583) (lf 1022407284896333838) (lf 1384583) (lf 1384583)) (node (lf 101716973740197) (lf 8191093041535610290198) (lf 101716973740197) (lf 101716973740197)) (lf 2056431) (lf 1026922978548154426)) (node (node (lf 12013756563) (lf 1022413883576811558) (lf 12013756563) (lf 12013756563)) (node (lf 15503777987) (lf 8560172043696106668064) (lf 15503777987) (lf 15503777987)) (lf 1908921) (lf 9060728956)) (node (node (lf 1297089471455625232) (lf 855774098549407756) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430134419) (lf 8560262128882793775160) (lf 14430134419) (lf 14430134419)) (lf 3309881) (lf 12080382028)) (node (node (lf 11611234467) (lf 999877188910546958) (lf 11611234467) (lf 11611234467)) (lf 6376087639) (lf 3539327) (lf 117655261069388)))) (node (node (node (node (lf 1138821) (lf 1035945569556414550) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 747685501624123412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1876195) (lf 95666438012974)) (node (node (lf 10403045515) (lf 124809065988116) (lf 10403045515) (lf 10403045515)) (node (lf 33539064422427) (lf 8191246163922941165590) (lf 33539064422427) (lf 33539064422427)) (lf 8523751535) (lf 8926511180)) (node (node (lf 5972893717) (lf 1022424879901212728) (lf 5972893717) (lf 5972893717)) (node (lf 15638012101) (lf 104464610983972) (lf 15638012101) (lf 15638012101)) (lf 3162371) (lf 1026915280557473836)) (node (node (lf 125906229502117) (lf 792711602964168718) (lf 125906229502117) (lf 125906229502117)) (lf 122609976533143) (lf 3211609) (lf 125356406079588))) (node (node (node (lf 172037) (lf 8456634464) (lf 172037) (lf 172037)) (node (lf 7010555477762724118670) (lf 1044931877552914452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 108203214782563847118798886) (lf 125356406268004)) (node (node (lf 783705509597364358) (lf 1022413882771505178) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819308705) (lf 8191183115727181119514) (lf 12819308705) (lf 12819308705)) (lf 974931) (lf 119855828041818)) (node (node (lf 14698111115) (lf 1022435875957178438) (lf 14698111115) (lf 14698111115)) (node (lf 100344827939109294114897932) (lf 8117504232420335550502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3178773) (lf 95665833738286)) (node (node (lf 1035923583015338118) (lf 8559964868217642598414) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1794139) (lf 3408231) (lf 7516979254))) (node (node (node (lf 204807) (lf 124803965485068) (lf 204807) (lf 204807)) (node (lf 11879702673) (lf 693636810013884438) (lf 11879702673) (lf 11879702673)) (lf 893003) (lf 8926396470)) (node (node (lf 10805715085) (lf 1022431475360464928) (lf 10805715085) (lf 10805715085)) (node (lf 125907571876035) (lf 855785095008026656) (lf 125907571876035) (lf 125907571876035)) (lf 8523800663) (lf 1035953267547095140)) (node (node (lf 6375612439) (lf 738667307118788620) (lf 6375612439) (lf 6375612439)) (node (lf 62127843418185) (lf 8560289146082511536176) (lf 62127843418185) (lf 62127843418185)) (lf 3309861) (lf 119858847760438)) (node (node (lf 11879653541) (lf 8191093037137563779086) (lf 11879653541) (lf 11879653541)) (lf 68725987057755) (lf 3391869) (lf 1035930175722487866))) (node (node (node (lf 1384581) (lf 124804099702798) (lf 1384581) (lf 1384581)) (node (lf 12148162724) (lf 7674638250666331865110) (lf 12148162724) (lf 12148162724)) (lf 1859755) (lf 102263641997370)) (node (node (lf 151734014066692) (lf 1022424878693253158) (lf 151734014066692) (lf 151734014066692)) (node (lf 4899528773) (lf 8191291205416773091360) (lf 4899528773) (lf 4899528773)) (lf 1024123) (lf 981883686356729900)) (node (node (lf 2617548835) (lf 855775198061051916) (lf 2617548835) (lf 2617548835)) (node (lf 14832787653) (lf 122058542137404) (lf 14832787653) (lf 14832787653)) (lf 3506491) (lf 12080611404)) (node (node (lf 12550758563) (lf 1044939576684904462) (lf 12550758563) (lf 12550758563)) (lf 14967062742) (lf 94563100622855) (lf 119855223881804)))) (node (node (node (node (lf 1138823) (lf 119854284406874) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 882793492458504212) (lf 1433647) (lf 1433647)) (lf 57731139018789) (lf 95666572345390)) (node (node (lf 13624369291) (lf 1022408384944848918) (lf 13624369291) (lf 13624369291)) (node (lf 94905178115550791936065562) (lf 8191345243114743496726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8523735087) (lf 117656670437462)) (node (node (lf 10805780631) (lf 124808529051708) (lf 10805780631) (lf 10805780631)) (node (lf 1663051) (lf 8191147093527231856678) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 94566322405420)) (node (node (lf 8412526040113556504708) (lf 999877188910219278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9076770979996205891734) (lf 3440987) (lf 126455917822054))) (node (node (node (lf 1351813) (lf 126452159610982) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715618958) (lf 127550328635412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076870068535266394310) (lf 12080611335)) (node (node (lf 3288473615) (lf 1022431474957811738) (lf 3288473615) (lf 3288473615)) (node (lf 12416589985) (lf 972881983452151834) (lf 12416589985) (lf 12416589985)) (lf 111830139851395718072385586) (lf 119855828156506)) (node (node (lf 14832378011) (lf 1044959922079203408) (lf 14832378011) (lf 14832378011)) (node (lf 14966988943) (lf 7674674293757002055728) (lf 14966988943) (lf 14966988943)) (lf 3293461) (lf 981880382721572910)) (node (node (lf 3825541159) (lf 855768601125404686) (lf 3825541159) (lf 3825541159)) (lf 104576584816600607743361050) (lf 3457387) (lf 125352782102582))) (node (node (node (lf 335889) (lf 1022431474018287628) (lf 335889) (lf 335889)) (node (lf 3959873587) (lf 6493974572352735019030) (lf 3959873587) (lf 3959873587)) (lf 614443) (lf 8926511158)) (node (node (lf 14027202705) (lf 1022408385884373028) (lf 14027202705) (lf 14027202705)) (node (lf 1630279) (lf 8560118000500578123808) (lf 1630279) (lf 1630279)) (lf 2023655) (lf 125353252061284)) (node (node (lf 6375563279) (lf 1044912086343385100) (lf 6375563279) (lf 6375563279)) (node (lf 1728595) (lf 999903583229689912) (lf 1728595) (lf 1728595)) (lf 3211569) (lf 102266661601338)) (node (node (lf 15637815465) (lf 7674638246268285353998) (lf 15637815465) (lf 15637815465)) (lf 1826911) (lf 3506557) (lf 8486529196882861523002))) (node (node (node (lf 1646737) (lf 1022435872199081998) (lf 1646737) (lf 1646737)) (node (lf 11437512780695877238806) (lf 7674674279463350894614) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1941613) (lf 102263642095674)) (node (node (lf 5838921751) (lf 1130525563401519142) (lf 5838921751) (lf 5838921751)) (node (lf 5436416069) (lf 8191345248612301635616) (lf 5436416069) (lf 5436416069)) (lf 2056411) (lf 98967590256684)) (node (node (lf 12013854883) (lf 855780695619272716) (lf 12013854883) (lf 12013854883)) (node (lf 14765670596) (lf 999907981678854214) (lf 14765670596) (lf 14765670596)) (lf 3350935) (lf 117659824799830)) (node (node (lf 33538393350181) (lf 8560289127390813863950) (lf 33538393350181) (lf 33538393350181)) (lf 53332690018385) (lf 94566926254124) (lf 126451354222668))))))
set_option maxRecDepth 524288 in
private def p16804 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17342c2453b8b9a14ea2a4c5810a9116362d785928a8f16bc2a344618b9211822c3c5c90b8d15fe2bf85868af715fc2c645658b4e15922adc5a70ab5155e2d385568a53174c2bd40158ba2005225fc5cb097d01a629480688a4f149c03445218a4201a228fc51f00d10a6627e8298854313f4150429b89fa0a6a14fc4fd053d140e27b85028a1713dc285450989ee14221dec4fb07790f0627d83c0877313ec1dc43bb89f60eea1dfc4fb077d108e2098422982f013c60b4bd980a22f625e4c1cf17912f2e0288bca97df105c5f74bf9809e2fe2152c50105492bc60e78af0835f01440d741b380a206ca0dbc051036d0bce02982f2836b01440da419b807e066a1e6c4ff07990f2e27f83ca855b140415643c989fe0f221e7c4ff079d060e20e8182859b106c166444588321112082c04f020904260278108820f013c08340b7809a02da055c03d0155040e0278102885f105c2174431882e10c2221c4190885110620c8440887f106421f4199807e06620cec03f0339067e01f819e85bb010416e42a78a020a9a154c50105510aae28082aa8867105c2194023807e008a603c4ff180d06c602881b0973b0abc09785711739145e1f9849c802b145c00a4c338192033456c4099816e026404dc09b08f930c61b6836f006530be0a68149012202aa28ac3eb07e2208224ec49d09aa1452616c41d08ee067410b44db86ca1342011c06f0046067221bc415093a136c0d484369857134c244850589ee1412614c3ed0a19309e13684d0984b00fc5d84c2383762402610c04106fa0dfc1d283d308191ae635c8c1f86ca0f741bf45db87aa302a2e7c3ad073116d62e485b48a47173429180688b6716cc2e785da8a8717442a145258a4a01a229cc5d30a712ef61ec87fc8a5714ac5de8250983b01a405186c30a41306e2a7816e98330f641eb8688982f048c08145678b9e159a29ac5d10a691b0e2e9852a8d831b0436180868a4b149407a85c10a79154e2e68552824f049c0434c1589f6097c09787ff077615e62bc85810b49304e27e8b929807137460145958b9e1652608c5810af116e62e485b897a713f45e94c0f97321752606c36107c20ee2605c4fd025e0f941de4c0989aa126c2864c0788ea132c1e74c05864a11f2601c0ff04fd16b62ce85ac9803129423e4bff862e021a5f5c501171e0aac5c8826904d62faa5e2cbc500d12e3e280847b03ee07e45c74bfd8a9e15ae2e6856a8adf169c2b74bfb86c20e2228ec4970a3916fe24b850c88c316fc23045d78a020f2c26782ac8a3314642eb4bdf89f60c842458bde97eb14040f982b30551147627d859d0a3a16b25f4cbf50b29166e267837a8a3b166c286851d0962175428145e38bca166a2d6c4fb077a0eec22d8be88a2713e4289459d89ee178c2f3851d0a3217542ce8bfa8a37146c2d64bc780d22f1c1424bfb877a0eec22b84b30a052fe6074810887430d9c1b4803287370e84261839a97ef127c287c4f909b2143a5fac5cf0bd12fce1938323006510e620a843897e3106425082f109c611125f7c1d5039e10ba0d8c419083a06c25cfcb9f0a1916ee28e85bb08c1168e28d85a297db17642ce4beb86560ca40194be9896e14325f3c41b083a00ca2c8c5c90b212f962eb85d90b892c4e0e681c716252f8e5cd85c297c30c8427c8bdf8bce14642ce85e30a3a17541ec850309660ee25eec49717b713e42874bd982fe06da5ebc417091e2f025e6cbcd0bc52f560f38245044916f62de846097a7097c14c4bd183d6097c150450d89f214322c7c3b9066a166c2f2858e979f166c5e6c5e50ba915762e4855c979706bc25181b2979301440d784a317712f1e2b68bc58b8214925e1c03f039e05e40ce4af98a72174c2a642a584c60a921c8c4c5099e0e621c6c38d07221342578c17903352bbe02881ed03de06c2576caed15de0bfc57c4aeb95d62bc417b8aee95d70bf41818aea95db0c1c1818aec978314040f8847c977f07241404bbd8ba6157a5ddc0530622021a566c2b905822b322a8c5d30aa1006e028801a9773073c0288179036508a61148bb8803706cc00d8086977301440e881b48b1317442c4457189ee15c42bb851d0a3617542d183bb077a12cc22b850a976f0a441498086976b13e426c851497470c6c0434b998bca15c25cac4f904be13641508bad0a1d20ee3cd840c902f14045d1442d882e10b2283c8410a0e20fa3ffc12f05411e6e5cd85a88e3b098c139457381fe058a283c3eb09f22e543f18b990a3a175440b85e70a3215cc28384b509a61e6c41d871d0ffe2ece284845905311c761578baf0e392ec614582788a0f1ffc2838503055e122438e879b10762ebe1458829832e09e240bc4f90a22144c25884d708aa205c28183d307ae20a45d4c4ff06d60fd419283c8973313e42b885e30a22144c25c84d708ba205c150812b025e20a41e8c4ff06d60fd419283d0972b2e545cc4ba789f22ea428e85d5174e15cc28c85e70a22144c25884550a092e9e14d84b5174d2eb62f38bab8bb215ca5d4c4f90ae2178c14d84b90a211ffe1ed87fe974f0a7422c8504974b14041524ba383e20aa25d0c12f03d60eec25e82a0973f11842f385bd8bb216f25cec4fb025e0a725cdc5e50bc52e663cd8b97851609ca5cac2630f352e4e26c851097230f3c26782aa971f0f3c1b883730065) (q (ReplayFast.packedGroup 6 0x9324a0c941122206f4480494183960704477438f861e0e3a49ec9411276100449e49418816100c4a04d27912e102c44a4d25883e234a691c04b008e22a2690c0c904a1347e22f83be9a3b105c20e81db0339172e039807d01b6037c2e5438f8832106c1c782f2849b08841264d1b86260b7268cc3131a29345e471841f122d345606d835c987b30f41254d13978608e2688c4170832343e041808108a5343609b81330065342e0bf826c9a132f0c6818d07891e10b2661c123198534160e981b29a0705e40cc47af84d21eba5a3c445189a10fa58cc43303b610b24c7c98f163208045a34d0181a2311267fc4cf07860f1c5c782ac99fb03fc5354cfb8242041a67cc07b02050e6617884e3073130a626b8c2897d70f1c5f54c1b8a46306a67bc48f043133d622384a899e730442f78bda8abf031412580a30d86157a14ccbdb08ba0a62678c31705b933be2d185df0a1133b624b848506b212a2675c447048612aa674c179035d30ee2678cdb18760aaa18fc31f0791339e0cb848f0429172624b83e30b921432672c26704e5338e1b283dd06f5338626184f499bf2f8c2864c7b86b20f6c2064831891e31ea283c5071061337607680eb09a13206640845299b709a40fb82aa99b303d41408cd78ade14fa66ac48f085d334e0618035008e03942924cd182de153454bc53901f10d4616482d086970d2c1a845658096011c54b424d8a4e159412645338afe14ca667c0df06b9333617e8522999707ec5bec0cf16f9332621482dc998f03bc2684cc581ca03d22abc02517fd14c60bd819c80cb01940308067030e155c29f8531001703d400580a299870e4c0824cc18a7603e265fc5530a5a028a65ec0e701e932ee07681089973155c29f41ad84f605dc0d640b3811602ca65bcbdb175a0a6265ac1d70339327e5f98c9e99670f5c1f18c6e97ff01045ff4b7d811e02aa5bcc36b07392b965be8b7908062b92658c3a106f932be2d98420959f02fc05e8ace995b032c06089c699570c1449f4ca9926e23f421a89428bb30c2c2ec4ca782ee061a652c20b0335328e289879b8f3610422e6c3dd0b99328608f8106993f128423e4c9d82b6273264dc52f0a7932662f685a6992f122c2844c9581d20412649c4b708b60ee2648c0ff04f912e62d285a3182217b425c4c8f8942138c178843e991b117c15044b98a26144422e84b90541322e24f8512991307b410c4c8783da08f2642c24302d20b1a63ec12f053d31ae0cb82768feb097c63e45cd8b9a174663987a08b9b0f4c32c85cd18d61f5412f882d09b214442f385191756174415787850e1e1fd440f828b17c209e42698197104931e60d48c0298d7173463987848b9b196463c83d30cb231d43f585cd0e421e8c41b880318d60c8460585a30bbe0a2c13c81970a06134c41e4bef89422fba641c08f0065320626f844498d30acc6344c7f84c60aaa63ec5a50b4630442f685c108ba2ed263dc197085d31e61e984d90b4e31bc5ef812f18ef1f2c639877498eb1e8c639c28b0e3931c613182a698df16742884c6d825e0a8422f8c0a98d7115c22c825f025e0a842bc8c0a98d307cc1524c6783d20abc5e94c6583da094c10c457d8afa14ec07a44bf897e175262ec25f1805316e23d821897f703fc26e8bfa981b048c0834bcf86160b723dbcbcf07791ebe0fb8ba48cb319643db87af06ca30323dbc3dd0f5d1ece03d835c8f5f1edc3d983e50f861f143d58bdf18b61ebc26b8510981b0c941e447bd823e040a3adc197091e10ca32cc7c318ba196432b8365181a134c3ad87bd05160f741bf827318c70b64133826500662fcc09b83ce981b31743e287b707be0fd43d784d7181a1442630c1f11749317e13184d098bb0f7c1fb8c5b8f6e1ecc3d587c3075a13841b187c517be122c604850705e2128421f84a3088e1ef42698be10bba16d421082cf06f931662f385190a05315e24484d30a0531560f882a4989f07dc61dc1f90741128e26f84a297df0bc41a44be9856630ea1c4cbe90711128e2268443887e110c23184a317de313c0d74c53979a1412628c13917d5313e0bc842e989b07540d74c4b8bbe140a624cbed0771311e168857f00d130362f385191819311604b80b6988703a4620c121020530fe0f882aa987b1594293424f8a4e15941274c3b83e62e9261cc32506ca30de1ee83c8986b095c12a80868b630f5419085b0985b0d941e44b9187aa2e42606c7ab17c30f6c5eac48b0a052ece24583d917262e765e7850297270d841ec8b9186420ee2566c1df08a5096e12d8259010d1ffe07481028bcb0c841de42518a4e1594128436f87360e641b781028ba707ac1504471815e174a1a5c4710695176616582f28ba7005428f458f89f6163a2e8c4f7176517360f48b9c8133013404c45cb882e30b22e4c48317c1171e2808b908b8313f43ff451789f2145a24ec4f90939136e27f84da8b6313ec60645af89322f522d3c4f91725164e1618acc853b13f414e4421882610820c4c0390311061e01c818685a300ec16842d380760b4a051c0350145029601a80a48203011c08040b3808a02ca0d6c049035906ae02481aa81f300dc07c40f7806e03da07ac03701e90b9e02582e685cb012c172451189f214422c2c5d90b6112fe2f284be8ab317042ac45558b821552297c5c10a5d158e2e085628b03) (ReplayFast.packedGroup 6 0x1f241bf87d707b60f7c16c87df18ae17545cd8c8b0fcd065e3e487e3173a1c143f284830fae1e9c3e983dd06b20f6c0cb87df063e315a0cbc6710ce6065c3b24b9d8fca1f8c3eb87c906b2121c3d387d307ba0d94338867307b61d941bf831f18ae1f7c6318b96863f177c28d85dd0b220d941bd837f074a0b3c206833107be0c7a3d3c7d707ca1f243f387e517be1e9a2d6c48b07aa12dc2588b9d1721027604e8cd88b3b16742d68cb30a26168c258845518951e9e2d387a69ba703a46c94dd181d2373e04b813a9b9b0f9c6e5c4d70b7d37261b183ad0739371e083810309c233726e2c3150082013406981269b0f09ac1564cc7822e331a5d9c3ef176530060f98c008f6f168c6c345b38f6e16cc62b4dc181ca149226ac32108c110e626a843884df05ec1374c6b850e37020cbc48f0eb6065c10d8c6b05b2029c1334dc3822614926e0c1db04f136fe1778b469b7b16ac2064dbb8b66140a6dcc2cb05b932365d58bed191936de25d8b909b6b0d6424284ac9b67125c2544cf3805633ca6aac12b029533ae1ee8d5499cf20c46758ce6991b32341e04b0189fe0c9458083cf02662f9a6d8c2dd06fd176e19085da9b5f0c541bf4dad9abe08ea2f7cc110bde15dc2d1836107da143422d83c0930f0cbc4c34dab87c62e426d4c4a50475369e103820d08f92e5624f8b949b4b11e411e4cf783e233da6d1c25f054103ae07581089b43120c2814d9f80f6097225fc413097e315a6cec2ed0599366e0f48ca698b3125c62c4d1f9a3e0a826ccc2450955175e12285d69b2f2ea409f83d09b2b11cc10c473987e61ce221cc49b0871364e0a4814d012204ea6c8c1d104b9363e06a8c4497a707a45e94d8d88f60f3a6c5c13907a1362601f82769b0f177c5ea44b9825e0fc425c83ba900f0fcc4034d85827231c26c1c041007e10ca6c0c591066135fe5be81449afb099c2684b7989c22de26bdc3070a45324626e8c909af30bbc613c4df087d301626284f4888b01440298444892b06a42d7402f805e00c461343bf892a170a14ec3bf08be0a72580c4a5180929b62528348830709940c149d5960227540b08a6c830707bc0c14d71807e00f41094cf3805e04ea66cc0f10275334e06c80aa94d3272c531816115cd27464e88a6902c22bfa4f7cd7102ae05544f74cb793562b745308161139126ae65b8a8102b226aa624ca01144a05844ca496192da25240b08960921b05644d448c9893212aa220c4df0881175e2ae84870932079c23082271192056448643cd8bae11ec1e643a38722305c1d14b1988662c640cc4c2998520d841f68c490bcd314e2da8587084607fc2554c0f99f609ca3dbc48909a6108a1b9c3c91a1a0f2c1e68373065600ca1e4c37106520f220c6c32107b21edc62b4183831a060a131c263187d2f4e2828c0f17a516160f88214890312042248585086d2f6e6298bda886f112421b40058226001264fc419193d31662418c589743045466c458f8642163a27ec4fd1741329e26c8cf297d7043466943c387862faa287c4970a1d0d4608a8cbc85cf0c0c17341bb8376329a17dc2fb06a135de0e281868b9b0f7c2e64d6f87d6169a3fac3f10fe90b460ed82d084df07641374d5f83aa357a2e5c4650b95350e2328d42816702ec0594ca583ae3292567c0c1159d32b60668cac97a313f45e84d37819e34da674c1cf19d12f260bc8bc895e300fc5784cf399e62f4a65bc15502ae27a262ccc590a1d099e1338d6e88b3115422c8cb6824f07740934d7585ba00ac055423583ae06620fac42d0335026e0fa823501351606252834c85a310a40ce400980761604291800905a1077e0698c4481bf118c239821481b7036c055409f83be037a04ec09f013a11f26b9c0dd06b935c65438159135935be13280329adb00c40cd4d6b89160c841ec833098bf140462f45bb987e2f0411fc13502622f9a11bc23f08e608da113c499044d125620a84950b7515ce1f985a70ae6151c2f64b9583d62e52663cbc50a7a32f2078c0f1198d35a61978d67811602ec0524d65841211f26b1c30f010d32c62738cdc843b15bc1424213842611ac10e4021804e008400c802d1961332618b8cc89ac30b4c2c1858905c933160858cc49abf10ec0d94d5d818e0cb40524d5b85f20b926acc365079d355e2a6816e9aab0d941e54ccd8096333200fc17b04d9005e00b801f010d002e361800a9aa704545df8cd799ae03e26a8c4e109be0bca137c26f03390256049809508f9001601b816f0a9a153c29c8523000a03d2681c1cf1a05149601b852485cf0b2421a82e69a9f048c64a4d4d86320d7269bc4a51a6d352e1a0834708f93526293856f0501351e0748c169a8b0c941e74d21805202da0c4c1bb02ee06225d1c363075a0df206fc0df1745224e01d8301178916de44384351125161621185850b6d249e2538d20924b249c20589249183025c5f348bf9182102c45f4d4388ee350a43ec0bd10f9350e10d8cb50431350625388d69a7f045c46c4d3d8282050c4594d2f822a03d2696c319199d24fe696893505fe24fa611cd2f184623b269dc11b0226225a69cc0cf1a6f023c05b4d35807e00f410d4d338ada0a12698c08d014532d620b841d196934be0e381c111bd34b61838303125d2a5e54b85209a57030c065885e801714e40054d29927e102c4a1424d894e))) (q (q (ReplayFast.packedGroup 6 0x46087827b03560a0c2ac856c801b00343a6891703920714484824f11cd0036006892f0e9a245c08a8011114e039407a853d011a15542b0408d81ca011c497874d122e045401b8419083614dc29e8543178a0bd449f82f9125a0bcc1c1810104f606a447b4011801a24bc3a68917022a00dc027808d04e214f42cb85bb10f201142908551049a239c1a880f5117a038c00881870b96216c102891c8b97107420d803d0fc90936006892f0b2e02343a685bb10f21334139874d049e24240228917022a00dc20b841d178634740cf88f7126a07ec12645bb84e214f4027874d122e04541a880f5117a038c46080750205165e06680cb12120b144694271801a24bc2aa82710ac303340608597121221e447b830f83a206c611581b084e30034497808d0e9a245c08a803709822f14025892d04e20c3c18884f484e300dc006892f011a1d3448b8115178a011443c804b125a35041a2893112660ffc02488f70e9a18c42668419177209d2046c2f5060a0be41388930801b003445e808d11a6054c0a88640811b0af44914065811a0314051400d801a16ec469400d801a030c05e885b10f200f4026833f118224cc0ab88a6801b1d3448b800d082e10640dc81cd126a0c6c229400d92461d3c29685610b960aec3a684cd04ea239c48b8115099624243cf800d0dc6216a006c0370402028c00585f3001a0194290479f88ee119410a45cb8e9a105c20e824f12121e7c0cf8bc303f6172c47b824b043e088462288788f3f1d345de474f8e9a245c08a8cc08e9b0ae4491464192660cfc43c45bb899615aa2dbc22d188916ce0a1837e8b2f24bc20b841d019a0304063890910f2216c6528b7d11ce07ec0dd456b827e0dfa225c04903821482138cd411259093e2668273196906ae0df827b0355065e05e80c910e5027e20c81970f82197c33084170f7e1f1c3dd87c50892027c2dd81850b660f4c1eb8c070f69027e0cb87bb0cbe19842768d11049e0aec162809f124a2342127c2710b2e133412742718cc2165c3f18d1c849f09c43ae423f883210740e881b2845302342af41a9883210740ea81b2832f065c2db81a9123608a42cb8bbd122608fc3218cd88453165c2668273045222943b482bb120a093c06488cf023e328408180e911720f443a7424f8b2e244c15d890503921e9420b87990912134c3b4824f0ac22f4c125424f8b2e244c15d89050392223408a856b050908a62cb8913099a105c20c841d008e09ec08788f3036606dc1198229177206e40ea8877120a09c449080bf0c821e64646844b049d191e045855e847f013c028879e835306a432381a9032e11b42658477082e119420c841d083608fc69a8d430e5a094c10a8bb9033a08ec0428081011e00cc16e86e30e991d3e09787888e9b132c26680f31746041a371c14106fd08fe23b84cd1b1a2fa411f82aa8b77165c49582bb11d9120644f88b1086a22a20d4c5971779065e3a68419083a087c0db8417032e06a447a82bb0b761f843f6874f09a6061424087ea8b7723bc2dd88f30b2e133420b841d04e6067c37f81ff11bd16ee23b846503f634d42cb871d0b75065e3a684190dca1b8c66c81968f3f229413d88f28b6f165c20c85b68e9f165c23b84cd08ca23cc10a82711b191d3610f8597099a10643a681a904e61e7a3a6c295083210740db82b511e916de5de879e8b2f36f415c88f50b2e1d340d484190b6e21041458c8c8e9b16dc20b84190f7e1f0422487c48b2f16dc23682c108ee36f415c82390b2d16de15c84ef1255165e20b84190e9e1d4c224874c875332a41d485970a7203d42db8898995732ac1848307127532ae65589429bab105c20d8d1a9b7b106420e8d0491d324b420f88e89b77198437281a90c3d335e66b88dc99b311dc2668cd89b1b1e946bec6ff055e1da22ddc46d08ea133423287690c8e16ec37f491f90ae2474196891e8c3b1fdc41c423f8c3a187c11f4d63909a232c10088c491db119423b821511da2442471c90311c6080442a48ed899a09c4476892103fe1bfa6a0c41908360e4c1794d2591be107c47b4cd9847e0aaa66bcd25118933461ea882e8fc713343f18477082e119420e827119ca2a145f380a704310a0666b8280991b105c20c8c8c977b133413947f78fee0f5c5de47f790460f6c3fb4c07883a106c6034c8d8f3211243cf44219b7610823d3c0c90f4d306e08d8c1a980f34346034c8b91ba35044654c7f862a0dea460c0e9118131f6247844d085d318e1f283bc98970f5c6de8bfd97da14645c884b317390e8e26283a2975b14445d685d297b7014c6b14bd587ba2ea25cec3d917a917be0a889f486c30fb41b085ef191a0a842f3845d0a192b8627f8475065635f219bc5d50a110cce19b845706650a6626c8298950b076c0cd41f784d207dc15649ed93da2b840aa8a849727044c66847e785b20dfa3f2c09100651f8e01f82748aa7070c12585610aa6148c00381868fbf04bc63e84bd07751c163ef83c088c3118438247df8b4a15240b347d7855e2f6a3e9c2ed06911f2609c8d8d18fd1e9e08c816f17fa0a023b2c4970a25089e0f38245044d1cbe1f78b928e0b177462b44fd8bc62e6427e4673821e3522338c0d1016d0c7e18782f283df138427a41978f4e1f4c1ee83650ce219cc5ce87050fca065c0f7847b03da0dcc1e7872f1a1a) (ReplayFast.packedGroup 6 0x3d42538a7a824f01144da804914e2159445788ad045e352a07ac045136a01245388565115e22b406981d10456097407a8d4b15de01245388045136a034c11588ad115e159407a843d013103d60248a71008a26d411581d101a609741078969008a26d40fd800300aa016465f8565000e22bc45681fb024e352c10380f4824f07ec10680f5830e29ba079cd7719720d42046c2210495017e24687d680bb004c00082cf0996017c02e85b31135017602f8001059e132c371805f0026017400082cf0996133420b841d01e60234093888510d6039406080bf11ae232c65281ab047e231466b88c701ea32e40c441278996017c00082cf0b65023601e841d0836023202fc001059e132c02f837c8203240413d891880bf017c08080c70026235c06282c51215040605c8d4c80c30004167841f1a4a345c13d889c80bf132c00082cf00be21740308863071e0df2030c8490026213400082cf099605742b5884a80bf212442380e500be049c0308161108901861c380010592004c426805d00c23404172857b10b21514119810110a209ec15b8854824f0574425405f9092049c422814710be0334429830f10a2211c0728013109a017c15f85bb10a9051e4318127067e2112093c84700020b244248013109a018406080bf10be214c0d58865024e107c42782bf049d049e00082d30afe15046624013818602f40098d2b108a049c424833f02ae218a093c0c30026051c69581ab10ca02f4422830f10a20cec42e8435024e013446081b0824f000420b8419007e049c36b41b18026030c05e88451a56212c19f815310c5049e20f884e8027051c06580b9002606c4047830f11f6049c20e8417194a23ac0dd81fb0155049e06580130362013401e808f17ce038c02e85550a7a03d444a4013800202f4009836110f60b240a381ab1106107420b8ca510de107c01e80610172049c02781ad0632048c04382d303a2160c438858905cd06b600082cf09960df2093c0bd10f600040a381ab1106107c26084cb082e219c093831910fe0e7c1c2816d101d049e05e886700020b240a381ab1106107c030812710fe0e146b04127817a219c000841f028e017c05c8417083208fc43882e7086a162c36c855b024e06b443a4361861a3452009c01302820bf600082cf09960dfa17cc001059e23a421a8d24832f136412f83608027051c047833f032e02e40a980131175065e0a380b9032d06ae18d850a832f02dc1168928828f032422581970196242c0a38157067e243a0a3c8a103560cfc45b8153121d0036064816e800300342f9800080d30be45e2406385fa2f12009c22d016d000600684210ac200040098943038236f447e4013800215840348001002607042b0800d1baa051c1cb88fb0816018a1cbcdbd0ac1018e031805f0372105c20e8dbd110e2144611819b03f60ea2009c00100c6017c0dc8561001a37540a38417083a34a444c8013033607ec1cb88650753002c6ab43978ac20004034c013082e10746528dbd1281004e6de8c22800300042ac89370026051c0068dd51276032c4a18d3b112e00dc666854e802700040068dd51956051c20c893d0752218400985d9072e22ac5f58d26802715841d48641000221840068dd5195616dc49b8147001a375449d80cb082e106c16e80831a76349c0348beb0b2e15ec29288ab117e004c64a83831ab50ea60a3800d0c623754000893b019615846558417083634ec69382dd061616dc2cb8141117d00062b0800d1baa051c000840b07520324160890a8753051c2b0800d1baa32ac2ac85b702360ea4362c037152d0ea60a38001001a37546934001801a375465585590e9a15840a3811b08321d3c00086c51b7a0ea23a7c5b718351d360068dd5028e032c06481b11a56242c69c825316f9153e2a7816f028d190601b8035108d16de6de82708ab31564006459781ce14922b0c4c109e9112e06480c310a509c6025804911f106c6065887c828f00341388147001a0de40d884c1058613d20d8c4210019051e006856110d6105c20d8cf11baa237446b8307110a112c42680c7028e06c408a8117119a371446c41b18362231418788c7009223740e380390a4214e42cb8cbd1165165e06985b711a1051e46b844b109a031c44288dd060e06c446281c700720134020847708ca322c6b182170c0e051c46085431135051e303884d110a22cc698852d028e148c1bc8d3e8897221420b841b0896045c18a88d88897013420d841d0082023c01980e3110a235c46e81b1118a071c22580cd11960c3c463817701ea14f42aa8ccb030d112e46e81b1118a071c46b83070896013420d841d0082023c01980e30a4a2212225c4170836012c2cb41b184e206c4260837909e906c646e8dd511ae0c1c20b841d083607640cd8885006e17cc46c811704e206c465282dd11960c2c69e80cd039623540258cc6836300dc0fd830708ee11944268219018e002c22581b1118d0c5618a82dc8c63132c1bd45f386f209c22e5c0e50b7709ec5d04597979e23522b0c00d082e106c68d800d015a11b423a834d0ab3105c20d8bce8aa3047c3ff45438216370229bc46d08ea0d32285c41708322b32210c417083633c2141c2af0a1509c62658417083631fc16e424d89a6122421041ab809e03a42e541a988ea11b41a7400d801a2242046c04d1905)) (q (ReplayFast.packedGroup 6 0x1c40d281a70d42184c36384d70a2e17ac2f385b50b0e146436684830a0a017c36084490846006c62981850486037c300405f8906088c336805f0c02339c31941a7809a014c058834b05fe0fdc1928581034a069c1ef8c090bce14641258d59025604e433f861b172a1972125cbe10c1e356409581390cca2e5432542238272171a0d3c0b1034a0bfc029804d06960fdc192834d09421a8c6e685e70a321b845f0868c834b02c417f8053009a0d2c1fb8325069a12841ef84b1034a1b1c2df85ed0a361b840d3868c834b12d405882ff00a601341a583f7064a16040d286a10c26145c2f4856718f2194a0d2c053009a0d2c1ef80b105fe0fdc1928581096216fc2f6851b096a06940d3860f0c4e0d946ac87c902562eb433241a786b20f6c12541a58c3612d42588d59025604e45d6867e81fb128422240fb86c60eb41bd40b18d320e1425086e50dda129430f85f10daa0d641118ba90d5e02c41ed86ee8163014c0288043009a013c54c8b37170a27e407d80fd034e069417082e3016211c2111c3850dda121436a835909421b94252861f0926013402980510d7e13ec1ea8321166e2e144fc843504460efc2544385809a014c1a5834d064a0c3e1fb82ff80a6013c27083ad05a70d8c1cf424b809a013c54c89f902aa1042124c40515ed091e0748cf9188901961018064847f00645db41b185fe00ec06581190a41051e01a80bb0a3d049e1b184e10b9d01e601b803512a901de1298c87046e2f2406f407585723182020c03b065a0bfc6234019984a0064321403f8116307200cc019007e2ec431e401980ea010409380190baa2e6c3438dcd17461a0a00cc12700ee0f4c03a8483092e315c03c85eb0b0e006401f80410c1a1a2c31184310eb6111c6cc85f480f301040938075174601e46e68682824f049c03a8497028e373400c8041174618445fb864c828f0d642418019007e01042f585e70b0e146425484ad084a111c12184311ae218541228602824f01d424b804117461a7c17381b10d6101e634f84d700ea0fcc2df407780ee01041c083a500ea2e8c1bf8365075201e46e5869f047e1a6a03cc5ed17be146c63d86b080ef01041bf84cf1b12188a03ac0190c2e127c03a804117461a9417381b10d6901d6612862280e72f346d0403d944a29242058a4c803b17ac2c38db28037125c2554019861e00640208ba305a600fc32a865b0c9a10c422386490cae092c24b83870bd6161c25483590ca1006603a801900822e8c082830f05a601cc00e803f00ee01e409386df086210cc223844d0dce118c235847f091e006c17984970c1200f433d82b30472090c123403d892e143c6cd85eb0b0e00f42554127861e09241c2812705a6125c0208ba3007e10cc24785f90bea0b9c2fd83650782051c2ff85ed06b2146c6104385807e010436d8433091e1812124c04117460b4c2468249070a179c2138c67055e304c60885e10a120f4c1bf836507510e165d58c67084d09262468075003201045d18105061e0b4c00e803f00f2125c21082af070a10c4226844705e600f4123c397095500f601e803f0082091c12481ff040625c44b1895712e60bdc21dc0470a8510861698497091a01d4039803f008201dc03c8d9b070a10c42268433088e006c231846b084212a4255824304720acc33183590cd110860208ba3072f10842e1430f872e0b4c0208ba3061e193432883e708760dfc1af83650c9e195c1c385e70c922fb45c8443b861e0f4c62b865a861f10ec18783d318ae1b2a187c041174610ec18785e707810c3e5f6804106fe0d9435882d317460ea41af803d0d0e0c84187443b8876179c21e80410d7201045d186a917da16c4349443d8082315c1e983d706fe133c1b28d890c5510ee0208ba30781109e33a8c690c7510962698be0872f0e5c0208ba30baa10865cd83c185a60f041f983eb0d3d0ea61d4869f07c61a6a1e0c5a705a50ea61f383ed0d610e5e0208ba30baa2e6c169864d0cae0e1e6e68650870b18d4634866e86c308f45e58236824f049c301430f9aaa0f02173c32107b230a2172c4b70b7d0b4e0d8804117461ab436883e9003201d4082807300f20fdc32f80ff0dd61a5c1ae835915350afe1018b0e849711fc24484831b061b6a11fc359189508be09d8144842f302c22f87de841f057c0ad8a6a8377274c0ae89a48363010460f4189954e3274532418787d233f20a3c5f90c160f9c2ff412784a635c207ac0d31b21026602289b50aca049c04c8aa101ea06c204cc187037606244b48147013201144da804914e207542128427152a29bc19685f7040229ec069825c8363061c0dd818912d20264303868f065a2a542158a6f040a2a1a0c3c1bb031225a40248a710aca2bc40d88a6f154203d436e868f083e061c6dc8a94837706244b48099009229c42b2848f03622a840dd830d030e2a6c07a868e837702642478045136a15946dc8a95024e15940248a710132123c0d88aa1031225a407a832d0d1d06c60ea83110876114a0c4c045136a051c69c4187861a0c2c54d832d152905f61858db8828f01245388045136a08cc548412786762a6a04cc045136a026405a8045136a026406a8a9b019e25a40698a7b00fa01245388565035e06d4674817d087629bc10b8aa1040203d43034099808a26d42b288af115a049c1a3809881eb) (ReplayFast.packedGroup 6 0x257c4d082030c8d0c2e028817302e209cc13c8bb9098a133c5e481cf087e021c1d4830b06f90efe1df82bd16c10efe1df82430a2e14cc140827b057a2cc2299c2bd1489047e08f8ce5020503de296853b01ed0a0608a8280877f05c46728103057a2a4a1dec3bf077914961058cd28a3f012402289c48a2f145c28f81cb037a2c9228fc517163a07045a14517837e07340e48b208a2707040e68ac68a172b2c0df8ade836301144b38a8915262a2c04581cd1aba1b0c0d8450582460ea227dc1cd1af5074611581d1035d10165a08b69094e2dd2058c26b016102961598be9014a1ebc20244d593962a940ad8a62899729645538155137d06260c48151029e26ba107c1bb041e053c0a989b48377132c10781ba899726e452a81611555131e08a852489870c4c1ae4197825e065a23ec1ed082e123c23e429997322e6c12f8298898307a41578ca6897f13ec1ac8321095a17145f68db70b7912be1898cce8957009c05b449f885235b4664420f82a2083a24ec0811b3d117e014845e892705fc0d9432d93160cb45b4448b84be1d7223fc58719d90fbe1f7895d018a28c21f7c0c7019a25621ddc36d077620541f7882288bf009c136443580a20754043441f90761d92208c17b033d0fb60f48da2877f0efc1f183e70ef50efe3c083ed0ef90ef63c9878907c21dfa1ddc3f1100d0afe4c782bf03fe08144c142bf857e25d21c4c205070b107c0c3437789c237221b6c3eb07d20f94406435f94ba05544e142fb86420f541de42e786b21e6a16ac43d0b4636aa164c3dd04ff0c946ac426187d61d920d1c3eb025e16720c3c7190e361c0426c8711030e1c341ee87070e2e0f6c24b8c5909662ea46718709074a0e220c3c7110e361c0426c87170b921c1a0bac329077d046e167800081fb1a6437683590da9037e2428359095d02be16a83b306f9027619083d518c5020e51482bd142d01be2708dc7076213d200ac0830f65002606f8009091a1e4a004c0df099e00245cb8778801302bc2678b970916005421a82e701be0ddc26584c3098e0d7c1ee83d30f121d743b487a307c216c412f83590b42178c03780090b1e161c2d48d7d0f320284208848f02d210b40a28447013a124c25440af81be133c5cb87a4802b037c00a86ef070a117c3d2406f891633bc2d84015802a10d406f83630986133c1ee806f009e014435f866107c20fdc5f480ff14e203f46dd406f802a10d417380df07ba0dd41bb836306be0f4c1fb8cbb06da04ac09f8141015e0f8403783bb0f5a167c2d280ff0b2a152454e8969152a0e2c0b382fb0a66359a057cc730f1101be2d8859f0b2a159c1f0800f015e046c07f818700de300c5068a9504fa044c0b681bf112634ca08dcc730eb902be2d885a30bbe12d45ce4015886a0b9c06f837506ee0d8c267835f07ba20e436986cf0daa1ff441187bb06420fdc65d836d17d21cbc1f780ff025604fc0a081350e92167c5068a9d0e0a29ac4b48a95030a159c2ca811b0602022c057800502ea0e2c0b781a30592152c13f8261002910d606f8363091a1dfa173c0df06c60f7417387f1101a205440e85ad05ce0d8c06f83dd101a0f9440a42e789ba037c3e384b101be0f7417387fd1766208a173c0df07ba13743da84dd07c216b43d640df86c60f7421a848d05ce037c26b876b08fe1dea06fc43505ce12341ba837706c6130c26783dd07a6037c3bd876d093a1e0c26980730f09127624587851b9a0d642f585e70b0e14646d98509088e13d421682b908d6123c5d286f7055e1d8206fc435091a0b9c1f1849d06be0f4c31380df09721d7a24ec43505ce0f8c5ef851080e701cc6e642e7891a10d41ee83630efa1e043b782e7092e1e3a246c4cf172d11fe1f185ac886b0f741b184cf08fe123421a8b970eed12361f383e3101510d61ee835f09860d8c1ba847f091a10d45c8448d901620ac26b848506b216fc2f585871b66111c27a828b0f0d11fe1e9881310421fec1908c29092e20d221ac5a3086911c66d7837a88bf1c7415c82a488ab0394697444b87e20eea224c3e3087a144428985a3192511160a08ba8847b07cc159823c887b0f8c2f6851107c617b43b284d90cb10a6e25e829a886b0f4c1f185ed0eca177c21a85110a2612c422a85030f8510d61f18c98886302540554427848a2322211c4fb09a90cce01a803b066510861ec8c96880b09ac0d2438987e603fc1c483f317690cce1ac833287870f741d04019803223021e0c01919b10efe00c8ae0875300645ed43a380322c021b9c01906e5099e00c8266874300646284397803234321c3c01919fd0e1600c8c4e86db006461d42e380320f0a170c019193d0a0e00c8c3084b7006461a424b803230ba111c01904b5069e00c8b8e834b00645f9418580320e8207ac019177500ce00c8032810f006404340df803230ec0958c6e80d3012c034408d817e0232008c1bf002102c626783a28013134c00440a58a02300204cc48d050501be1f78bfa80db08ac07a404186da3672007c0470131002627b84be80070cb4004852d014a000c007804080d3032c034405f809a014c1a583df01620bfc1fb8325069a1604250805f0d9218643538507093a17a42f385670a321ba403684b518f21962036cbe10d21017e05882ff00a601341a583f7064a0d34250849308e61604036806b00de)))) (q (q (q (ReplayFast.packedGroup 6 0x18c04180bb018f018c13b883101060534054828b04e6133c1bf847105ba00941da808681070644143827880d3029c1bd838106ce0da407b82dd00e201e2031c19b00d2066c03182c504ee00fc5be814b0aa205a416180bb061606e406b8035018e28145188a3707de28bc0238307010619ca063c54116862cfc0638a7281af25642a0897c818f031c2aa4063833601a4031408582e63532031c19b010a0b14031837b099e0306161827280c7052c6a38063017705cc0b882c304e6133c238805f010d018e13b803f03720a1c2a180c104f2133c05d819506fe0cbc05d803501ae14f429784fb03ba05f41ab8b3f022a018a1abcd6906ae10ec53c44fb93be27942aa89a8817702ec06389de865f28c45198997065e0772001c1cd0005077601a80451ace14b429d80d7140a28c451b8a2f021e13ea0ebc1d703ba09e206bccc501f2045453940c192b2252c4c2898112ca03042aa40858336035c0b88085058609cc2678471002e02aa042c0850a860a1c267827906fe06546ba424b8496156406380c1129115664b580bb139d092e06180cb017a253a0cdc19b00fa092a0cdc19b0299018e5a7806316951556183843a8a9f299c0b08af68a9b05540ab89e28a9707342a045499362055c4fd4545809a033c043419b82920244145819a877f2b3c65689de833709e413984cf04ca0dfc0cd82d9077e092a2a1c28704e513ce4e38a5f02c22b52246c15514e909de2a18277029a1234279831d076a20a413c81db08a605cc21a80f509423202246c48d06f509de054827709e60c741da882904f209cc0ed84cf010e0dfc0128cf084ef0dec1c084cf06ce332413b454385162e5c13c84cf04ca0dfc2148a848a7f30ac2698cae8a6702d407043bf80d6099a1c2c27b1aa500fe01f84ef007e13b401f827904e6133c1c283dd03b6339438e83bf06fa3324012802b099608be0b9822e89970c5c0438171045d0efe01f84ef077d0e8e27683a2887f009417043bf807e13b401f83a384f209cc26784c903b60994672837d08520c5c664849f08a60094104821105c10e16276837a86b71244218411b86fa046c26842ef82aa296a0c4cc43028903de02880f6830708041c2416f82b2055455040f784ce00cc0bc827681cf05640aa8a0c81bb05544b4409b80120df201fc28b007d02264cd8155141101e60c180a7030901be0c484ca80d303746a680dd09860e0201fc069094e00fc03c806f027e050c13984cf06b628ec55a898916b2039c07b806480df01e401f8069094e026c51d8ad9022603e429e852f18660f7438e8ce516b205bc0a0813b13120224037416f95b22ad40b7814f14fd026e03c803f07ba33940468d4d01aa305c04ac3ad07ee32da046cc0504e501e60468069094e00fc03c82bd16b5023603484a7007e01e451d803703962b64619811301f214f40318b65013609ca031c04b00c501e603c8273099e0d6a006c11301f22be4006407984e6133c046403f80d2072c2a0803e80df080c051403f84e6133c04a8069094e090c177806f007e02e403c83ee86b705cc03c403f84e6133c037803f028a05cc15e8a4100f335341ae831306f901be0a18545144100fe0e5813f0282288450d895500f201bc1018a01008e043c17a8a2306f2353450f80d5060600fc4ca42f586122f1a177c069094e09cc267809506fe0bd4177814d057a29040a6817304e6133c6a6837a85eb09cc267837f0292052c68c82bd1481020e13d808285df04f468c8a20850332c40824095823205a403481cb094e09cc26780950a7e0a040a28545029e2842140cce50e3a321414083dd0282072c09d8089012e05544cc89450406157c10f82b48503129c6428273099e05a40468169029a024413984cf04f2339438e813b02aa267402680cf1a72092c11882110745025613984cf023205a403481cb094e02540a2854502de14fc505416f99ca09cc262842a812b046403481cb0a7e09cc26784c504f233940b480690396129c38e806f140e282c04683dd0282254c1018095140601445e48bb919d210fc10f82ef0abe022413340958276022404b855f0442264a037c273099a13240378bf8811b053468c837e80d30efc38e8ce500d22b7c51e80c9022603e429c854d02de02345418157029e05545ba8ab913d60cfc04b8b6b027610241e28b72811b305c0818b6f002a102c5b5406999ca09cc1df871d039202542998069011a0a0413d8acb029e2aba046c543144d01a60e4806907ba05040468281198a09ec29e8acb165225ec29780c90406028c044813a811b043c02381c9145a289c51f854912be09ec0648203006a2efc6a4856d05ea0d6c2b18a4b011a0d7406a89a080d3043c0e484cf029a0dfc04d8d190a9600dc1408cc504f614f45658b3500d22cea2a5ca27149629442048549839228b4513827b0f4d151668a8d1906320df2299c1c904e613146728541141e10ae60b84f48137014c2154095877e072413984c504f22f245dc8ce9087e0254087809b043a331204dc051144e14cc04d8543829e2852299c21f0a6608cc522409584e609e40e48ce5012a150608a853f81f2087610e853e885705340a4809b899e0504048837f0596099a04acce9043e2f242628bb9087e014426784cd0992283c661837d059605f4133842b0136025429943bf86160efa299c1c9147e) (ReplayFast.packedGroup 6 0x414574430b823a2a9a124c24907f20c2a0ecc387079d06660ec819881b31c7467980d887472afc546815b13e50e3e23e81ed1a25019606281c9040614ac032435f86a2326c032431793ea2b040ad8a9086170d7c5aa4117818a02fc4a641118222045c50442ef8bde2b02082c1050117022c52c411d82ba2992082c14f152102f60a8814f1359026e073899e812b025404d83a10775026e0a48095062e047404d8aff029a293c2cd8be91a7227f405e8b9281bb25b406e895081b727d4548815515d102ee28082b304a62fa416382130236042c23e826e8137047404a830b029a0c5c2cd8be91a7204d41c080db02620e840d88cd300f6041404d834b041205f42ec82ef094e113405d430b829a0254054859b17d231141c08095029a04d4098831706160d2c12b817d0bb2063c63e420b891e082a18bc31707ed0d9e3c88763055e1be21afcb53080e2b521abc1ff0627275c5378155158909265aa8b5108022b4a08ec313023a0fdc1244095812a0dea197c4a508f90c8e27284d0862f0d941bd401d803a1d92189c303023a09241e3837a823b0c2c0a64093823a024a185cd1907010c1e189830d059909261248307061610042018b86860f2bec57f83ff15e90926183824886172e2c2058b8c86070d9412c83ca84930c0c1248afc860f0fe41fe83fb15e50c0e203840917110bde2d885a30879097612e894c85eb080437a42ef906a207c1ec87f8840f081c39883d70e6d030e06480c313050b86000830305ee24e216ec04d00a60d2a147c2ed00650a36241851c82ff27440bf8a9f02aa27f2107c15f1399009601289dc81ab03546a641bb834a29b2046c20f03760d7c0ab808c85130a2446d88b502be21b2144c28911860564434428982a2054c440428793de29a2107c12b041d09fe244853e84ef122c3b441a387ae068a133c44507a106a62438426832b06540d4419388a2064a00cc04d003101061918040807300e42a9421787ca085a0bfc15702b226ca03cc17f03c501a603c806882f705fc0bd81e284bb08844bb425984fe0fda12bc05300660614165837e84972f745f1801a847704640868a80819708ec06580c9169908ee56a80cd15ed08be06480bd13c5086e51a8a53094e29220c9c19319a9083666f84ac8417063c21940bb81762752104c4f30a9a243453d420787b60f543a041f58e8e1cfc1ec873282df05bc0fa815105dd07d64e0814f1361077655e89f102b62a2a0ebc1c70d2a0f5435e41c78d121b341ec86b28303342c1368181047505be53389cf02b62aa205dc16f017506c604880aa81b3099c139408384e609e426680d880d301a40418b0b038e2d0a0cdcaeb119a131c4424195871e14da0c8c119178d062623284770435051e1b283c91b61047e23284770431046e2348c5a8217118c6ca40f9830a1f9c01940f7834a0d32070c7770eda0f5c3b740d98422359206bc033030a0b32063c223058d00de12c82c6806b00dc01d803512b501a60418068817727fc0ab89b6816700041098853120a24441c488e0815f2d340ab8a7681472d6c545827b1655026e04d854902aa056454d409b8a9e273a04ac36906ca364a017c41b005d00860238020811b05644d1408b829e055c56040838396070c0e48079162900ae022808b006a148c015852d048a028a034c06900f306e4684851680d307140e68b1080c707242a0403f88be04ea015c069028d00860248045134d000e0158021009a000c03183dd007e0024145837d172e01e46728279099213141328c05011e2df41088209032210a404a82e108a501e60c4808280570084001806307ba0a2c015827301061324262807881071c74672808280f30134067808f16fa0234147828d010e02541b3836901ee01e204ac11b015e099a046c27304f204a427a84cf03222ffc1be4025804a2ac2010c0630042000c015403f8586047a015c00905160df40b8817304e609e46028c6b0aae3322012c15b14e9008603180030136018c01084c31a32000c1ee828b0e3a09cc6728279180a3324015822e8043000c012802106fa0d8c26782730512041401f8095077e0ae42c980b301122e4c246840b13c1009604a800300c60f7404680e105161c741398ce504f2301466481db004a00ac26540b3891a277a046c00305160e8c04640958582000c139827904ca133c1be8ce509920254414820d040e301418b8cc9087e2b3204ac00303ae09cc267837d04f2127c6024093839a0bd2041cdcf0289000e14584ed007e018c00183dd075a0eec1fb8b571682152c51a40039a5a0b040014017805200b409d400384e60994262827919ca1c740eb806307ba0b1415d8083028a373c162806303ae09e413984c504ca0aec0418ce506f20f7400b84ed0856095c0d782c504960aec00182c504960aec01b80bb01f214e404980b3075a0fdc04a83bb13b606fc2a0409395da147c049852081830eac0434017858a018c0eb827904e6131413282bb01060514672871d07ba0ed41d9801681770454089810b14c1000e0448002816705540d88a7c8127144c2854017802e04ea041c3790282082c652852516fa036412e809309da07d423182411772110c282806e80d314d4059400394422bb450c8a0112aa289c50f810f0005018e13b80631062020c1bd8069099e03040a6408381060c646b980c68107)) (q (ReplayFast.packedGroup 6 0x6ee17f8658813307a415783e5025e15c40dd829f0b4612d42ef8098832311242f38bab087a168c0c841ad84be13640d641c5962607145b042dd80620b720bcc1cf02f10bbe28082ee83ab0eb41cc40bf991e2fc40ea82f1075a12841a98233035e138c1b7807b1a4100ae05f802a823f047c1c7431787660ed4043430b8aa20c2a187ca39145209ec504430b854e09ac3de42ff965a2a3c13d8b5c85fb0c7421a42f99a720512168c2d10062332217ac0891439057618b82f502be05744d742f5937e058452c40e38bba17ac07185be85df0da413580ea85cb1e4c1ac8778809b0f8c1ac804c8497091412542e387e20fac40f42e183f204d415442dd894236fa01bcc61102e14c4137813f006d0a662c38591090a0cd425680a104863222035c06b15b62b641ff8adc832312e425e8c6c8187030c56a80c512d9048e0918190851f090c6da428388261224230401380260f0a0cec0130339066e009819a8163004c05840f7802603da0c2c0130309030600980c08503004c1d5405d8026017206cc01301b10256009809481af004c06b40f9802603e2063c013018d029600980a482eb004c0ba427580260dca12dc013074108fe0098396841b004c17141f580262ffa0f5c0130505069e009825a834b004c0d3416f80260692019c0130065021e009808681fb004c11f406b83d607d45b4405f85160b1a027c1571399013624b820c802701ac16e8013061e017c026804f078a03f40b782bd03b9004e14082dd051e09d41ef849705fe000c00985e71b96143435081ab0b5a1a72009c01317da14646d084b30c66189c5c8862e851f1bb4364805f0b9a19dc0d183dd0d6d0a0637486ef0d9a0bfc3558dcd0bce2fb434a82ff0d561b342d886bd04eb0f7402f427197e20fda127c13919d501860308b5116a60ff45684249888e0f2a11ec2f10945088e2988000842f097c26c8bac841f0f8c2d085eb05ca0ee2103c4a50479056e549815b13ed07ee2bc85da829f2a1c0a78ae6821b04341ca8c0c83c3084c085811b071d03d60f080f483eb102c5b641eb880610045b341d984d604c461f4179977205e45e58c2683af05540b08ac8839b0f941eb825f03d6305425983e507ae04bc27e85d30baa15dc28185a308ae302a086c10d182d071e6208c048383043408441bd80061dba0ddc3d7042d06ae0d5876a835b116414c83368357000c3f7419f89c20d8c075419d834a1f4c01940b185662fd45f487af026204d414780b083371384141811280030004191419580020d6a052c00101490646000828083130004218411f8002369a08ec0011b8d044e0008c5e81e30004078410f8002352a086c00119b9041600084da820300041c640ef80022f02075c00109a1038e2588da0819b0c9453640b993ce276413d89ae816706f40e18b04813f134c3b8409b87e200fa045c09b189101c61c3815302ae295a021c1050086022c185406980d201c41078aa680e3054c0ac89be80d30bbc5744061874a092202ec1d90799014e16e81ba80a303ac607404382a6047201fc3d917be16fc2588321096e1edc1dc403b890a12fa011c20703e90066077803e8027071c0eb8c1907b61a12000c1ad0002014c028804f099a105c20c84f109da09cc01186370c72188417c81010901000617e8013058a0064009841d099a09cc20b81431a86067c1e08001074a0f4c27680b300760332000c019002600042b081ab057a241c48a8063111d000617e83c1002606b4162801302860f4c1d28477099a105c232841d043213c4139819f000200ee0098169082e10641b3809f07d6103c2d585a90a322e6c60485070f2a1e742698da0800313341398d4300020b3c48288e510ae247c17a4013802600640d684ed00d20144038805305c2000401d8043009e017408685210a72014c028804f099a105c20c824f04ea188431b863900c2120448c8455113101c603881cd038223c2038c919037e2402034c013035a34b417e81ad00020b3c009846d08ea106420d8ba307660ed418f8223032a0d245be81890289006627881ac802706b427884cd04e6004c18c8417083a00640cf8d15023d006600082cf035a13b427884cd04e601a420c841b17460c7c00981ad09e213b41708319000200ec6a680d51a2a02e41c480710322044c362888a802706b42768001059e24fc00984f10076133420b8419083a106c139806917460c7c00c819f033a008c0e781fb023e09c4053803301c6066c6e181131112226449388948033000416781ad09da13c4266827300d224fc232801308ee105c10a819516fa051403880b30032044c69186c5021e2264253889483070f741fb41138226060a0c4c3c507ed060e08c888a80e30624000841700e10336000841710ae23940c189208027004c46b80cd11950e26025804510f5043e000803b0a4e15bc142890311c60942038c8c5119e21341c488dc80d701c4035835c821b0434466810f113504360868119114507160e681bf038a2c220c2c18506f50fbe085821302362f5c0ce43cf94ae05544de43cb89c20eb427a424d888e09321e4c1c3039206f458143c795ca0f241e340c1876203021e4c40107fe2b8a173c3e705ce37321e3cb7b08162b9a16dc44f05b6341a14ec1e903d61bc214dc29b05390efe250844087570ed41d9825a870f2a940ae8a62820b) (ReplayFast.packedGroup 6 0xeb441683630cb200f43c2837b00120f4c16781ad055e0a2c107824d03dd015e3d183eb0f1d01263b382af0df500f642185d10fd220d4024882b007a01560c8804b87a603ea024c83500920fac4214049807a0fd4421803d06d6075441f804b0fd230242f685470bce2eac2f585b900921d4425283d102560c9427f865907da1c7c197880104ce01541a780cd015a02d416f82eb02fa059c21c827b01fa088a02ac03d002a1ffc1bb404b9b1600f2024c03d07a204ac02481390fd1012642182170f8500f63e188430f4231cc40c83f309ba00f43a885110bce2eac3f4814f032e174c415812b056d00f601e87a1008f0a2c1b284ff19c60f740178d45172e09cc1bf814d19ca04dc13281751a32095c07c84a50b02020c0678194807b206441581970fd231a43d04039986e04ea016c03d01ce291c2008a2080530564532402780ce1b12007c6fd0dfe1bcc15886f709b214a46598d56800f080c18c40058092012c0038b330676009c0248b3900aa016c02c800f000a28aa013c049000e23fc0258b33004e30e406880e9155a2cbc118810f045a2c7c10f8047015a05942a380290cce2c9c35d805500ae016c02c8049055e08a401c85fd12f208445834029825e1a0421e866a801f012c0248b3311fe003c2058b3d0726048a013c049000e2cbc00380491a7225e40748aad14560aec58f82b9164e0d7c5914007801e001c1198026800f012c5bf800f000e33ec6508109005a0744163400786820cec074800717de2ee4014802d03a234145608b7714862d245af8b1b03fe03ca014c34106762fbc00787bd1882040c04081b504560b1a013c105016e00a40138327036e02fc084410580fa01ec0d7802d02050346074800f17ea041406884ab0f7904160748bf505f103a661c800f1ba203a4159824681d304140078c391ba204941a3809701d21ebc0ce8bf8824b003c61c80e91ba204943d7816e824b003c0828349094a091a082c04900960cec6c78b3304662dfa051c7770f0e0f543c8408598720db203cc791077a1e3c3c98781007e1dba032c2e302b620b2017c08502e604941d9808703720af416282c3005e04fc0a183dd07ee0eec27680a300ca2dda017c02f076604940b9808700f20eec0dc82bd05862d7c2a08a42814710142a0821a80f3051c13a8c2d08d20582017c125076609641fb813305860b140b9808709da139c082817b005e04ac0098169035609b400188030ae61eaa017c12507660fdc161825909ce0414276836506fe04f40098c0d058a05cc0438079014600bc15e81730586000c0bc81ba81470ecc16182bd09ce04940098173010e06e4017800302f2196418780a30a82261a03cc315047e062c03c400b8016076a13ccb41146a29ec58f831f0b95084e1098a70839f0f7c12783ba82f30b0c09282fd04f205e40e783a885af0fac39c4223865a2d8a105c20b044502f626a80bd079d0ade1ee8302855b03841ec83db0f010a4e22782d70859088625d84b7173d07ee0fd85c0842708844da41ed87d6328a0e9cc431b0e31020d2c7cb00061d7a0b0c451031610ba0adc3e5106d01965a48ac116be01944c8409987ae0262033c0670a81013e0b0804e829f1fa412f87c2823700940ee84a702b6046a038c071029e2aea062c0c5183901760d281f700ba0ab4194832b01db09ac019408f858613c427f8293023a0a141ee8094805f13fc1b8802e806f01a402181451a72023c06780ab03da094c01b82c703a633ec620802d01da07540d9420584261c0a100c201040a25fc0ff896e840b08141018b0c84032c5c5a2820113190aae0258047071509ce26284eb04e50a161fa8b7884df105424d842280ff121403f41e183c22b5a11cc1511565088e020803280ef0acc03b421994fa2b5c0ab8b5e80130df400483808427000c379420f8e1e2ebc41241e193ce055453e415f82be26ec55b81591545057e0af89c902a627a20afc15102be2b720edc5690509047e001877882372b0c55e84a71561042e2378da481cf0d5401e840307fe288a03fc32107aa0d646c0820e80eb1ebc1f74037846e34dc11c403183da086423381e08003084c67b800118e600c403a82bd006d01d667b821309ce01d413782c70546051203ac501001203aa018c14d0002021408d810b0426140463982bd023e205c680834e800333dc10980750002088c0ed82a3057a01fc0188bf909c20bc203fc00103b60af41118cf70426139403f80310012039a0edc2130f5e31540ed8c608447084c0f88cdb04c60aac0edc3ef03b63012000c1f10002088c15b8c05057a2e9215bc21319ee07c4111826f056e2e92111c0010a020c74602819f021600041098cf7063a3384111844103e23014155811b18e602ec6c78353061a0bcc17f835c84472f0c08984df177101d6137807480ff076c28081130445000667b821303b60c6c0f88453023614046398531174a35cc0008009017e0252018c2c70546046c67b82130a0200c40ed8001001202541cd831117de114a018c0bb042633dc6398bc30236042c2208ce1069e046c0858c4500fe01f41a483ef006235441ce82f2863f07240df8b1e863b07c467b821304de0ae45d2431981ca07a217fc07d00620fba073c5510299022e62480e71326055c04542f1829a1404075837509e90a7e30e87f719a220120f4c57d0561))) (q (q (ReplayFast.packedGroup 6 0x3c04481a30edd00ae0448754804f0ae427a400f8012000c3bb400d89b2092a003c2b30021001601080110566001c69c8005144a022c01a899e800b004400382b31a72008415d800504122b5402d822f156605046a380611725001600882b9000e0acc69c8021007e02dc0e4800d000a003c5554005839203240158005004d00ae0e4800f843a0d42006c01100420ae400382b31a7200fc05b8295025604e40a0802b02fe0104064800f03fe0c4c674800d02aa0e144ed400d84261c9439583d70019010653589d3070a03940eb81e91a060d5a015c02b000d00fe0af8add135605046a380c916e22db42038b92806b0544509802b8ffe01ec0d84007802200840a2800717f20a8c280819e800f008400882bb05720a54066802b144a2b544b6800714d500ae00882b30042051415c80cd029a0f4c09c812b0576030c14a800900560afc6748279048a01d2015c12b001d008615e80118022008417087af01050046010801100be0b8409c81310f5e0b1c019803109d2310c27784f1018e00ac1fb81cf15d22d2458d8a9117022e0c06481c3061210ec521402b83d60142008c0210f5e004463482a518aa077c0fc80ab0336361407440118f5e00ac01082e1027204c4019801107ee07ac27080350156020201ac031004100460158011004200a46a380ab01ce3182015c0110f5e2fa412a84cf04d60b8403381f3094a05bc12080851abe02ec16640118f5e0084076806d01a6077c11a80a508d2008404b8be900ce09ac267821f0f5e00ac0588bf9039e2a445978b1b02ee004402982188057008409c83f700fa028a012c62d0c4a18fc01f8644804307dc5fa82e1054e0aa4033826b08e601bc338830b02ba008402e83f700820bb407b8d190295008640b806f058a050c63882a7055211ac0fb82e100ce036c1658b1908220804102803517ea19c41858025022e05740b88173098a0b74020833917b200bc0ee8057004202cc1d1830501ea044461e8251017200ac12e40db855211ec5fa82e100de19c4185815d054e133c03382cd098a0de41cf818280df0aa4239846b054e09ac5fa88170a02051469c806f020601ec0c440c7833208d416340ab98861ffc24e82c680a703f4183805280fb02440f980ab19a62df403e87af06c102ee2528207095e0d32051c0bb0f5e2fd409881350066029424882d9008102160198d79036501de28a80a280cb023c163404f8942137c5a3404592c203740ab8159128d00a601480da800b011400289c28053013c01489ae80af046c00440318a0201dc076805709e200c416382b3054634e40688001041a0212018c1f1057a340409e82a50061015e03b80ed18e6015c15e80651a01015e03b80ed00ae0acc15182471a7200040638285078a0252063c501018d015e03b80ed012e07c463082c7098a133c033829103a6014402b8141012903b612981de81a3139c075407798e601dc15d813905460af428080ed028203cc086808501a103ce03b82bb057a0a8c07681410a02067c04a40ed8272140400080c7833e0fda03bc7af00ee04d4041407780ee318413584cf098a1ebc09a8139006603a402884f1075e0ec406340e987760fdc06d407798c209ac3d780770a022fe4081810d038e31340738135027200cc138804105b2343a073cbf90f5e0e44170826b05da00ca068c03d02fd033e1e9825b053d033605b823b15b902fe6e98148816f046408a8a24814720e41f2882e8113000c004408582020fda029c03305d20d2c02980b6810704fc07d802f030902061d6805080eb1cac396828d0e490146176839e8047002401180030e4d008e009808100ea01440048023007e000c39140238012008c398847f01c5014604080750012111c041803f00a21c92041c0510e45020600480030e5501d6004807507e20f7c12780030e4901d603a80811b161d0a040c3e50e9101d616b873d07d21d22033c26901d9019609e803080b705440a989e280af315403a404d890a013201ec2ad0145002602d8c7500ca016c004803d00ae1fac2ea812f0bc62e6403383d90535019e02d880280cb00f403382af001204bc02d83b70f461c845d7883d00ca0634401406780b61fac63987a300b7196400483f1007a169c5ef87f900120fc432c85a7007a2f7c0d18c7680af002401e8421100501461d6828b03dd012611b810b0926067a004c00900260142023c139056d002602880490cb200243e680ff0fb200f415b83dd17f2011c15a8a8f07b61f2a023c0510012011c3b340498cb201440048049056e04ac02b8bd10ea6011c3d140578cb200240288049103620dc15b8bf902560fa407f84dd04be15d42bb85670a8e300c13e816702c606fc05687a30a82011c15a808880930124004881107e6196426c825f00a20adc0958bad0e8a011c3c740498cb2097c0288009007a0adc095805918262e9c2f38bab0542015c02480470539015e32c8051001200f415b812b00b2304c2f38519172a015c02d84250f2e011c3a5405b8eea011c39a405987be021202bc48f03260b6c32c805100120adc5d7812b19c6015c10b83b5062e1ca40d380a91911014640f8785001220241f4882d07ee19646b785e90ace014463987d480a31964004880901fe137412f8c5d04fa1e140df854100a22832004cbd50f0a00241b184e1022500265ea87d517aa) (ReplayFast.packedGroup 6 0x8e00580070002000c6c68011001a00741e58447090602fc5d183d3001e0b3c28483590bba16442c3833108b612a2010c00b000e00040018d8d0022003400e83cb088e120c16389ed048602fc1e9800f0a122f9406f401d875a138414882b909de0b04010801d191e0122010c377188600da00ec34505a6310c6bf40118022001c00580010006363400682c302e605c41e583ad06c6111c1be82cf03ea09fc22881870fc202646cb88268023001c00580010006363400682bd003601641fb8b768017000c000801104ee0074006800b0eba1da45ea878907ca0734097872d001e0b940fd85db0642063422e85a10532123c3cc4011803a13840068001000e0044007872d093200846c5878880430d6424183e518962ff41d285c50952111c013401d803a00043bf401d803a002e005800c803b000c00e84830a0617542f18383001a006c000800f0b621e2200ec00100060e0c00e801f80361e2200ec00d09a6000c000800f0f32123c259848307c22ff41ac85b10b8a163c2d080a10b2231946b5872d059e126467a8d068027000400187888003125c000800d0026007c005801d09ae37341f380730bd617a42f684b3096a000c2c385670b2a146c1558629001e0d641738ced1b6a103406487570126324200ec01d003f006c00f84e1001a09842f585870041007e1c1801f003b0034007835900260f6c241849707d607b4071841f003a05ac0b685910b0e0c241d383331b6a166400181cb004a2f1200fc013001a003c1ed849707d6038c6cb8587051e0192009c0010026006c00f800d04c217ac2c3800f049233b200fc28b0002023c3c3400180460004018800d04c217ac2c3843d0b1a168c1f8849709f200ac26c802f0cfa19e4025800f090a0c841ac807f05aa0bec676804d066a07b420f8301044204b40e581fd003d00be0068055004500ae21e85a300561ea2011c00d087a168c011802b8bb6003a011c001006200343e782f7001d000600680010642003a000c2610bd6161c008800109c200861d68027088e33b40074001804610f42c682610bd6004415d802100620edc24b84f907ee00cc2eb83d31852003c385848506b20cd40508000804700840038031092e008c01583d3006500ae0c88c290f9e001c39d402980061e92009c0030f0d0036004802b001a1f6c01c87dc801b00a400680130e25003601487b9001a001c3a38839092e00bc03b8bb50bd616e421b88330aba004415d8021048a16bc11381a1015a2fc4138820917f208e456a401380261e42014c00700721d2424c800f019e00a438a80130f2500a601a8321001a079c0144039806200d6004802f00561f4401087b1001a2084269882318b20f4c07d8033800a0252015c02f005602243c0402b805602243c9402b805600342698033011200bc004803d18b100ae019800f005604bc0cb87f50bca012c409403381121d62018c09b001d00be004802d97aa006a006c02d011200bc0068193091e002401a850103e2076401080110576085467b818f0152029c019829301fa021c0188c3f098a00e400281c1025100e60c980c1041610a4013403580121e4c01a823d0eb21d8c3c6803918b20f4c5d482ac8073143c2f38bab17da17ac12f84830966003c5ea8781055a09bc0d682971a3d00d6004801b00f100363ac87930df2002424b848309821d8c003850f0e4e17ac0f38245001a15741128447092a06841df878c805f02243c5402d81121e4200dc01b19c500ae1ef8c3900ed00a627b8282803f05ac062400b87b6003a002c01b07ee00a4017800b003e0aec15c801b0776033400288db115e05544404029805e002c6a782890245007e0148d4f00d1002e606802f00160aec069804305023112005c4f100360eec06a802f0196002c56a80af146a2e4c1ac800e8017002c2768404801713b4031821a800b00bc143808d09ce03c4005814d012204ec06c80310009002e65b820903920a1c04681410186011404582030015006e27682b7026613fc1b283b3008e000c00d8281003e13ac07e80eb016a00aa00fc01b050200bc032801b05020adc09b813309fe0d940238003003e0c9401c833d067e0604068401f80360a0415b813306ca0ecc1da8047000613fc017802d0466034400f81e3062e1514299402d80360a0415b813306ca011c00184ff01a200ae252818080370d9427f802f008e023c06882b70266000c15a8d0b003e0714032802f008e0ad415b8c0d03be07842a082f4801f0024007811e802700c4131400f8012004c01a800f003600b43b285e70a32368400980030559004e009802a805b000c04f401b8056004c001802b0a02006c1ef87650bd6161c1fb84e1075a067c1778269000e004401182bb004e111c0d486f502de123c077858519ee0d0c21480a701ad006e00d81ab09ae003c01a87650bce14645f685e90b2a159c001802b005a368425984b50eda112c003812b0eaa1c8c66d80ff18f20e2c3b982df009d00b600180e08037003c01a802b037a1d942f585870006120c280819f06ee049c1d6826b04d204743de81c70242357c5d18015088e0b44035802d00360f242a0403587d60fc43f9402b8112069401580350eda002428785e90bce17b42b38bab0a8e30e416483df07ea338c09581ab01fe31746d18b9502ce06840f28723015a0a046d44035834a)) (q (ReplayFast.packedGroup 2 0x2c00080031b1a120c007800d07b614242ea85e3000a005408380190256027400f401980e20cfc05e4005801a001c00580010006363400b800500220f1c00d83f6802f2f541d684e100460b4c1bb834509c20eb401182d30016001c00080031b1a004400e83cb00420aec05e8019002e067c23c84a51b59) (ReplayFast.packedGroup 1 0x900060004014400380060014000872d001609140f38499000e00341f2803b001d002e001800b00021bfa003c02d0025001600b8011000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16804 : (runProg 6 (evenMask 217) (s16804,get4 s16804 0) p16804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h26 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s16804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5703 u102 102) u120 120) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R Z7038 u74 74),Z1088,Z1088⟩,Z2461,(R Z4164 u112 112)⟩,⟨⟨(R u68 Z171 68),Z6092,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z7245,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R u53 Z2754 53),(R Z4419 u127 127)⟩,⟨⟨Z517,Z6442,Z517,Z517⟩,⟨(R u4 Z1833 4),Z7486,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5096 u91 91)⟩,⟨⟨(R u65 Z854 65),Z6823,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7788 u31 31),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z3620,(R (R Z5390 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5821 u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z7076 u74 74),Z1135,Z1135⟩,Z2581,(R (R Z4256 u26 26) u91 91)⟩,⟨⟨Z228,Z6186,Z228,Z228⟩,⟨(R Z1473 u31 31),Z7290,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u117 (R u103 Z2844 103) 117),(R Z4596 u112 112)⟩,⟨⟨(R u68 Z580 68),(R Z6562 u94 94),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u53 Z1879 53),Z7576,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3352,(R (R Z5189 u120 120) u127 127)⟩,⟨⟨Z917,(R Z6899 u74 74),Z917,Z917⟩,Z2240,Z3738,(R (R (R Z5413 u26 26) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5865 u120 120) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1181,(R (R Z7139 u31 31) u74 74),Z1181,Z1181⟩,Z2661,(R (R Z4309 u26 26) u127 127)⟩,⟨⟨(R u4 Z341 4),Z6274,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7367 u31 31),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u121 Z2936 121),(R Z4650 u112 112)⟩,⟨⟨(R u78 Z687 78),Z6678,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z2016 103),Z7640,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3420,(R Z5290 u126 126)⟩,⟨⟨(R u4 Z980 4),Z6926,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2321,Z3823,(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6010,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1251 57),Z7191,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u53 Z2736 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z384,Z6354,Z384,Z384⟩,⟨Z1773,(R (R Z7444 u31 31) u94 94),Z1773,Z1773⟩,(R u124 (R u121 Z3028 121) 124),(R Z4704 u126 126)⟩,⟨⟨(R u15 Z723 15),Z6749,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u57 Z2095 57),(R Z7703 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547,(R Z5332 u26 26)⟩,⟨⟨(R u68 Z1016 68),Z6977,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2402,Z3879,(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5792 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R (R Z7044 u31 31) u74 74),Z1108,Z1108⟩,Z2469,(R Z4182 u126 126)⟩,⟨⟨Z175,(R Z6122 u74 74),Z175,Z175⟩,⟨(R u96 Z1432 96),(R Z7257 u31 31),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u53 Z2758 53),(R (R Z4488 u102 102) u112 112)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6462,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1838 4),Z7499,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3182 u64 64),Z5159⟩,⟨⟨(R Z888 u26 26),Z6833,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2212,Z7834,Z2212,Z2212⟩,Z3642,(R (R Z5396 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5828 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R (R Z7098 u31 31) u74 74),Z1160,Z1160⟩,Z2602,(R Z4281 u26 26)⟩,⟨⟨(R u78 Z268 78),Z6206,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1497 u94 94),Z7301,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2880 u64 64),(R Z4614 u126 126)⟩,⟨⟨(R Z595 u74 74),(R Z6590 u31 31),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u117 Z1914 117),(R Z7595 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3359,(R (R Z5204 u26 26) u120 120)⟩,⟨⟨Z935,Z6905,Z935,Z935⟩,(R (R Z2268 u42 42) u60 60),Z3758,(R (R Z5429 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5962,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1198,(R Z7160 u74 74),Z1198,Z1198⟩,Z2667,(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u4 Z351 4),Z6301,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1663 1),Z7420,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2941 121),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z6716,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u103 Z2024 103),(R Z7657 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3467,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u4 Z987 4),Z6935,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2342,Z3830,(R Z5527 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6040,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),Z7198,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u117 Z2740 117),(R Z4394 u112 112)⟩,⟨⟨(R u65 Z424 65),Z6374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u103 Z1792 103),(R Z7458 u31 31),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u128 (R u124 Z3085 124) 128),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨Z758,Z6761,Z758,Z758⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7720,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3582,(R (R Z5339 u26 26) u127 127)⟩,⟨⟨(R u53 Z1032 53),Z6989,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u15 Z2408 15),Z3883,(R (R Z5582 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5798 u112 112) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z7062 u74 74),Z1121,Z1121⟩,(R Z2478 u64 64),Z4218⟩,⟨⟨(R u65 Z206 65),(R Z6138 u74 74),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z7262 u31 31),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z4500 u102 102) u120 120)⟩,⟨⟨(R u4 Z555 4),Z6486,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),Z7510,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3234 u31 31) u64 64),(R Z5172 u112 112)⟩,⟨⟨Z901,(R Z6853 u31 31),Z901,Z901⟩,Z2221,Z3675,(R (R (R Z5401 u26 26) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5843 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1169,(R Z7112 u74 74),Z1169,Z1169⟩,(R Z2610 u122 122),(R (R Z4287 u26 26) u112 112)⟩,⟨⟨(R u15 Z295 15),Z6226,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z7334 u31 31),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,(R u57 Z2914 57),(R Z4622 u112 112)⟩,⟨⟨(R u78 Z631 78),Z6610,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1945,(R Z7603 u31 31),Z1945,Z1945⟩,Z3378,(R Z5250 u102 102)⟩,⟨⟨Z966,Z6911,Z966,Z966⟩,(R u124 Z2278 124),Z3776,(R (R Z5481 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5978,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1208 u32 32),(R Z7168 u74 74),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u124 Z2707 124),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u68 Z365 68),(R Z6314 u31 31),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1734 u42 42),Z7429,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R u121 Z2945 121) u122 122),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u15 Z707 15),Z6728,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z2028 103),Z7678,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3489,(R (R Z5308 u120 120) u126 126)⟩,⟨⟨(R u68 Z1002 68),Z6942,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2347,Z3866,(R Z5559 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6050,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7224,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u117 Z2744 117),Z4402⟩,⟨⟨(R u65 Z431 65),Z6406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u103 Z1808 103),Z7472,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u128 (R u124 Z3097 124) 128),(R Z5069 u120 120)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6798,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u121 Z2126 121),Z7727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3589,(R (R Z5357 u26 26) u102 102)⟩,⟨⟨(R u117 Z1058 117),(R Z7003 u31 31),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u15 Z2417 15),(R Z3970 u127 127),(R (R Z5679 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5812 u120 120) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R Z7071 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4240 u120 120)⟩,⟨⟨(R u65 Z213 65),(R Z6162 u74 74),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1469 u31 31),Z7279,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2810 53),(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u4 Z563 4),Z6526,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1862 68),(R Z7528 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3331,(R Z5181 u126 126)⟩,⟨⟨Z911,(R (R Z6891 u74 74) u94 94),Z911,Z911⟩,Z2236,Z3729,(R (R Z5407 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,(R (R Z7119 u31 31) u74 74),Z1177,Z1177⟩,Z2639,(R Z4296 u26 26)⟩,⟨⟨Z334,(R Z6254 u94 94),Z334,Z334⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7351,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u57 Z2922 57),(R Z4642 u126 126)⟩,⟨⟨(R u78 Z635 78),Z6646,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u103 Z2008 103),Z7620,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3413,(R Z5278 u112 112)⟩,⟨⟨Z970,Z6917,Z970,Z970⟩,Z2316,Z3789,(R (R (R Z5492 u91 91) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5994 u31 31),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1219 96),(R Z7179 u31 31),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u53 Z2725 53),(R (R Z4356 u91 91) u120 120)⟩,⟨⟨(R u68 Z372 68),Z6330,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u106 Z1746 106),Z7438,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z3012 57),Z4676⟩,⟨⟨(R u15 Z714 15),(R Z6736 u74 74),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z2044,(R Z7691 u94 94),Z2044,Z2044⟩,Z3503,(R (R (R Z5320 u26 26) u91 91) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z6962 u31 31),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2356,Z3875,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6070,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z7234,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R u117 Z2750 117),(R Z4413 u126 126)⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z6422,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u4 Z1825 4),Z7477,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5081 u26 26) u112 112)⟩,⟨⟨(R u65 Z840 65),Z6815,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z2173 106),(R Z7754 u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3596,(R (R (R Z5362 u26 26) u102 102) u127 127)⟩,⟨⟨(R u117 Z1069 117),Z7023,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2455,Z4154,(R (R (R Z5689 u102 102) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5704 u102 102) u120 120) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,(R Z7040 u74 74),Z1090,Z1090⟩,Z2463,Z4166⟩,⟨⟨(R u68 Z172 68),Z6094,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z7246,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u53 Z2755 53),(R Z4478 u102 102)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6450,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1834 4),Z7490,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3179 u64 64),(R (R Z5098 u91 91) u120 120)⟩,⟨⟨Z859,Z6826,Z859,Z859⟩,⟨Z2189,(R Z7794 u31 31),Z2189,Z2189⟩,Z3632,(R Z5391 u26 26)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5822 u112 112) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R Z7077 u74 74),Z1141,Z1141⟩,Z2582,(R (R Z4266 u26 26) u102 102)⟩,⟨⟨(R Z249 u14 14),Z6190,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1485,Z7296,Z1485,Z1485⟩,(R u117 Z2845 117),Z4604⟩,⟨⟨(R u68 Z581 68),(R Z6570 u31 31),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7585,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,Z3353,(R (R Z5196 u26 26) u102 102)⟩,⟨⟨Z922,Z6901,Z922,Z922⟩,Z2241,Z3739,(R (R (R Z5414 u26 26) u120 120) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5871 u120 120) u126 126) u127 127),Z88,Z88⟩,⟨Z1182,(R (R Z7142 u31 31) u74 74),Z1182,Z1182⟩,Z2663,(R (R Z4310 u26 26) u127 127)⟩,⟨⟨(R u4 Z345 4),Z6284,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z7368 u31 31),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u121 Z2937 121),(R Z4652 u112 112)⟩,⟨⟨(R u78 Z693 78),Z6682,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u103 Z2020 103),Z7641,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z3422,(R Z5291 u127 127)⟩,⟨⟨(R u4 Z982 4),Z6929,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2322,Z3826,(R (R (R Z5504 u91 91) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6018,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1268 121),(R Z7192 u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u117 Z2737 117),(R Z4374 u102 102)⟩,⟨⟨Z387,Z6358,Z387,Z387⟩,⟨Z1779,(R Z7447 u94 94),Z1779,Z1779⟩,(R u121 Z3039 121),(R Z4706 u127 127)⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z6750,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7709,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3548,(R (R Z5333 u26 26) u112 112)⟩,⟨⟨Z1018,Z6979,Z1018,Z1018⟩,Z2404,Z3880,(R Z5577 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5794 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R Z7047 u74 74),Z1114,Z1114⟩,Z2472,(R Z4186 u127 127)⟩,⟨⟨(R u1 Z176 1),(R Z6126 u74 74),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z7259 u31 31),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R u53 Z2761 53),(R Z4490 u102 102)⟩,⟨⟨(R u4 Z548 4),Z6470,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1848 68),Z7501,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3183,(R Z5163 u126 126)⟩,⟨⟨Z894,Z6836,Z894,Z894⟩,⟨Z2215,Z7837,Z2215,Z2215⟩,Z3649,(R (R Z5397 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5833 u120 120) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R Z7104 u74 74),Z1161,Z1161⟩,Z2605,(R Z4282 u26 26)⟩,⟨⟨(R Z277 u102 102),Z6214,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1498 u94 94),Z7304,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2881 u64 64),(R Z4616 u126 126)⟩,⟨⟨Z599,(R Z6594 u31 31),Z599,Z599⟩,⟨(R u117 Z1917 117),(R Z7599 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3373,(R (R Z5206 u26 26) u126 126)⟩,⟨⟨Z938,Z6906,Z938,Z938⟩,(R u106 Z2270 106),Z3759,(R (R (R Z5450 u91 91) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5966,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R Z7161 u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2669,(R (R Z4324 u91 91) u102 102)⟩,⟨⟨(R u4 Z352 4),Z6302,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),Z7421,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2942 121),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z6719,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u103 Z2025 103),Z7667,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3469,(R Z5299 u120 120)⟩,⟨⟨(R u4 Z989 4),(R Z6936 u94 94),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2344,Z3833,(R (R Z5528 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6042,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1280 121),Z7199,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u117 Z2741 117),(R Z4395 u112 112)⟩,⟨⟨(R u65 Z427 65),Z6378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u103 Z1796 103),Z7461,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u124 Z3088 124),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R u15 Z765 15),Z6787,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u121 Z2121 121),Z7721,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3583,(R (R Z5354 u26 26) u102 102)⟩,⟨⟨(R u53 Z1038 53),Z6990,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u15 Z2411 15),Z3884,(R (R Z5583 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5800 u112 112) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R Z7065 u74 74),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4228 u112 112)⟩,⟨⟨(R u65 Z207 65),(R Z6142 u74 74),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z7263 u31 31),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,Z2806,(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u4 Z557 4),(R Z6494 u94 94),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1857 68),(R Z7513 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3235 u31 31) u64 64),(R (R Z5176 u112 112) u126 126)⟩,⟨⟨Z903,(R Z6884 u74 74),Z903,Z903⟩,Z2224,Z3677,(R (R (R Z5402 u26 26) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5845 u112 112) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R Z7114 u74 74),Z1172,Z1172⟩,(R Z2611 u122 122),(R (R Z4288 u26 26) u112 112)⟩,⟨⟨(R Z304 u39 39),Z6234,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1581 96),Z7340,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2917 57),(R Z4624 u112 112)⟩,⟨⟨(R u78 Z632 78),Z6618,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1946,Z7615,Z1946,Z1946⟩,Z3380,(R (R Z5251 u102 102) u112 112)⟩,⟨⟨(R Z967 u91 91),Z6913,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u124 (R u106 Z2282 106) 124),Z3778,(R (R Z5484 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5982,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1210 96),(R Z7170 u74 74),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2715 u120 120),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u68 Z366 68),Z6318,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1736 u42 42),Z7430,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2951 57),(R (R Z4671 u112 112) u127 127)⟩,⟨⟨(R u15 Z709 15),(R Z6731 u74 74),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z2029 103),Z7679,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3491,(R (R Z5309 u120 120) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z6943,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2348,Z3868,Z5561⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6054,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z7227,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,(R u117 Z2745 117),Z4404⟩,⟨⟨(R Z436 u74 74),(R Z6410 u94 94),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1815,Z7474,Z1815,Z1815⟩,(R u124 Z3098 124),(R (R Z5073 u26 26) u91 91)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6799,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u121 Z2128 121),Z7728,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3591,(R (R Z5358 u26 26) u102 102)⟩,⟨⟨(R u117 Z1064 117),(R Z7004 u31 31),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u15 Z2420 15),(R Z4127 u26 26),(R (R Z5680 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5813 u120 120) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),(R (R Z7072 u74 74) u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4248 u126 126)⟩,⟨⟨(R u65 Z214 65),Z6174,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1470 u31 31),Z7280,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2817 53),Z4590⟩,⟨⟨(R u4 Z564 4),(R (R Z6534 u31 31) u94 94),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1863 68),(R Z7536 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3337,(R Z5182 u127 127)⟩,⟨⟨Z913,(R (R Z6892 u31 31) u74 74),Z913,Z913⟩,Z2237,Z3733,(R (R Z5408 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5853 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R Z7122 u74 74),Z1178,Z1178⟩,Z2649,(R (R Z4298 u26 26) u120 120)⟩,⟨⟨(R u4 Z335 4),(R Z6258 u31 31),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7359 u94 94),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u57 Z2926 57),(R Z4643 u126 126)⟩,⟨⟨(R Z651 u79 79),Z6654,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u103 Z2010 103),Z7621,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3415,(R Z5283 u126 126)⟩,⟨⟨(R u4 Z973 4),Z6921,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2318,Z3801,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5998,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1222 96),Z7182,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u53 Z2728 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u68 Z373 68),Z6340,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u106 Z1752 106),Z7439,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u57 Z3014 57),(R Z4678 u120 120)⟩,⟨⟨(R u15 Z716 15),(R Z6740 u74 74),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2047,(R Z7699 u31 31),Z2047,Z2047⟩,Z3505,(R (R (R Z5323 u26 26) u91 91) u120 120)⟩,⟨⟨(R u68 Z1012 68),Z6968,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2362,Z3876,(R (R Z5570 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6074,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1349,Z7235,Z1349,Z1349⟩,(R u117 Z2751 117),(R Z4414 u126 126)⟩,⟨⟨(R u15 Z500 15),Z6426,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u4 Z1827 4),Z7479,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5084 u26 26) u120 120)⟩,⟨⟨(R u65 Z845 65),Z6816,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7756 u94 94),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,Z3599,(R Z5382 u26 26)⟩,⟨⟨Z1076,Z7024,Z1076,Z1076⟩,Z2456,Z4158,(R (R (R Z5691 u102 102) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5707 u102 102) u126 126) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z7041 u74 74),Z1093,Z1093⟩,Z2465,(R Z4174 u120 120)⟩,⟨⟨(R u68 Z173 68),(R Z6110 u74 74),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R Z7248 u31 31) u94 94),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,(R u53 Z2756 53),(R Z4484 u102 102)⟩,⟨⟨(R Z543 u91 91),(R Z6454 u94 94),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1836 4),(R Z7492 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z3180 u64 64),Z5110⟩,⟨⟨Z864,Z6827,Z864,Z864⟩,⟨Z2198,Z7819,Z2198,Z2198⟩,Z3635,(R (R Z5393 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5824 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1151 u31 31),(R Z7079 u74 74),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2598,(R (R Z4267 u26 26) u102 102)⟩,⟨⟨(R Z250 u14 14),(R Z6194 u94 94),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1495 u94 94),(R Z7297 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 (R u103 Z2848 103) 117),(R Z4606 u120 120)⟩,⟨⟨(R u68 Z590 68),(R Z6578 u31 31),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7586,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z3355,(R Z5200 u26 26)⟩,⟨⟨Z924,Z6902,Z924,Z924⟩,Z2242,Z3741,(R (R (R Z5417 u26 26) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5954,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,(R (R Z7143 u31 31) u74 74),Z1186,Z1186⟩,Z2665,(R (R Z4311 u26 26) u127 127)⟩,⟨⟨(R u4 Z346 4),Z6294,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7408,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u121 Z2938 121),(R Z4653 u112 112)⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z6713 u74 74),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u103 Z2021 103),(R (R Z7643 u31 31) u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3430,(R (R Z5294 u112 112) u120 120)⟩,⟨⟨(R u4 Z984 4),Z6933,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2325,Z3827,(R (R (R Z5505 u91 91) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6022,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1270 121),(R Z7193 u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u117 Z2738 117),(R Z4376 u102 102)⟩,⟨⟨(R u1 Z389 1),(R Z6362 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1787 u39 39),(R Z7448 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u128 (R u124 Z3083 124) 128),(R Z4708 u127 127)⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z6752,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7712,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3550,(R Z5335 u26 26)⟩,⟨⟨Z1023,Z6980,Z1023,Z1023⟩,(R u15 Z2405 15),Z3881,(R Z5579 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5795 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1115,(R Z7050 u74 74),Z1115,Z1115⟩,(R Z2475 u64 64),(R Z4206 u102 102)⟩,⟨⟨(R u1 Z180 1),(R (R Z6130 u74 74) u94 94),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u124 Z1435 124),(R Z7260 u31 31),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u53 Z2762 53),(R Z4496 u102 102)⟩,⟨⟨(R u4 Z551 4),Z6481,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1851 68),(R Z7503 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3232 u64 64),Z5166⟩,⟨⟨Z895,(R (R Z6839 u31 31) u94 94),Z895,Z895⟩,⟨Z2216,Z7843,Z2216,Z2216⟩,Z3651,(R (R Z5398 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5834 u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R Z7105 u74 74),Z1163,Z1163⟩,(R Z2607 u122 122),(R Z4283 u26 26)⟩,⟨⟨Z281,Z6222,Z281,Z281⟩,⟨Z1499,Z7329,Z1499,Z1499⟩,(R Z2883 u64 64),(R Z4618 u127 127)⟩,⟨⟨(R u15 Z614 15),Z6602,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1937,(R Z7601 u31 31),Z1937,Z1937⟩,Z3375,(R (R Z5207 u26 26) u127 127)⟩,⟨⟨Z941,(R Z6907 u94 94),Z941,Z941⟩,(R u124 (R u106 Z2271 106) 124),Z3762,(R (R (R Z5453 u91 91) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5970,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1205,(R Z7164 u74 74),Z1205,Z1205⟩,(R u124 Z2694 124),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z353 4),Z6306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1706,(R Z7425 u31 31),Z1706,Z1706⟩,(R u121 Z2943 121),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z6722 u31 31),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u103 Z2026 103),Z7675,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3470,(R Z5302 u127 127)⟩,⟨⟨(R u4 Z990 4),(R Z6937 u31 31),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2345,Z3854,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6044,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1282 u91 91),Z7200,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u117 Z2742 117),(R Z4396 u112 112)⟩,⟨⟨(R u65 Z428 65),Z6394,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u103 Z1802 103),Z7462,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u128 (R u124 Z3095 124) 128),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u15 Z767 15),Z6790,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u121 Z2123 121),Z7724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3585,(R (R Z5355 u26 26) u102 102)⟩,⟨⟨(R u117 Z1053 117),(R (R Z6992 u31 31) u94 94),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2413,Z3885,(R (R Z5586 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5801 u112 112) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),(R Z7066 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z4230⟩,⟨⟨(R u65 Z208 65),(R Z6146 u74 74),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1447,Z7269,Z1447,Z1447⟩,(R u53 Z2807 53),(R (R Z4508 u102 102) u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z6498 u31 31),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1859 68),Z7520,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z3237 u31 31),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨Z905,(R Z6886 u74 74),Z905,Z905⟩,Z2225,Z3719,(R Z5403 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1174,(R Z7115 u74 74),Z1174,Z1174⟩,Z2623,(R Z4290 u26 26)⟩,⟨⟨(R u103 Z317 103),Z6236,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7347,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u57 Z2918 57),(R Z4634 u120 120)⟩,⟨⟨(R u78 Z633 78),Z6622,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1948,Z7616,Z1948,Z1948⟩,Z3382,(R (R Z5254 u102 102) u120 120)⟩,⟨⟨(R Z968 u91 91),Z6914,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u124 (R u106 Z2284 106) 124),Z3780,(R (R Z5487 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5986,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 Z1213 96),Z7173,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u53 Z2721 53),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z367 68),Z6322,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u106 Z1740 106),Z7431,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z3010 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u15 Z710 15),(R Z6733 u74 74),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2030,Z7682,Z2030,Z2030⟩,Z3493,(R (R (R Z5315 u26 26) u91 91) u102 102)⟩,⟨⟨(R u68 Z1006 68),Z6944,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2350,Z3873,(R Z5562 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6058,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z7229 u31 31),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u117 Z2747 117),(R Z4406 u120 120)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z6414 u31 31),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1818,Z7475,Z1818,Z1818⟩,(R u124 (R Z3102 u122 122) 124),(R (R Z5076 u26 26) u102 102)⟩,⟨⟨Z811,Z6803,Z811,Z811⟩,⟨(R u106 Z2163 106),Z7730,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3593,(R (R (R Z5359 u26 26) u102 102) u120 120)⟩,⟨⟨(R u117 Z1065 117),(R Z7006 u31 31),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u103 Z2438 103),(R Z4142 u102 102),(R (R Z5683 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5816 u126 126) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R (R Z7073 u31 31) u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4250 u127 127)⟩,⟨⟨(R u65 Z218 65),Z6178,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1471 u31 31),Z7284,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2819 53),Z4592⟩,⟨⟨(R u4 Z566 4),(R Z6538 u94 94),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1864 68),Z7567,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3341,(R Z5183 u120 120)⟩,⟨⟨Z914,(R Z6895 u74 74),Z914,Z914⟩,Z2238,Z3735,(R (R Z5410 u26 26) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5859 u120 120) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1179,(R Z7126 u74 74),Z1179,Z1179⟩,Z2658,(R (R Z4306 u26 26) u126 126)⟩,⟨⟨(R u4 Z339 4),Z6262,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7364 u31 31),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u57 Z2928 57),(R Z4644 u126 126)⟩,⟨⟨(R u78 Z680 78),Z6662,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z2011 103),Z7624,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3417,(R Z5284 u127 127)⟩,⟨⟨(R u4 Z976 4),(R Z6922 u94 94),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2319,Z3803,(R (R Z5495 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6002,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1231 u120 120),Z7185,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u53 Z2729 53),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R u68 Z378 68),Z6342,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1761 u102 102),Z7441,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z3015 57),(R Z4679 u120 120)⟩,⟨⟨(R u15 Z718 15),(R Z6742 u74 74),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7701 u31 31),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3540,(R (R (R Z5326 u26 26) u91 91) u127 127)⟩,⟨⟨(R u68 Z1013 68),(R Z6973 u31 31),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u106 (R u78 Z2381 78) 106),Z3877,(R (R Z5571 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6078,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1364 u31 31),(R Z7239 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u117 Z2752 117),(R Z4415 u126 126)⟩,⟨⟨(R u15 Z506 15),Z6430,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u4 Z1828 4),Z7480,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5086 u26 26) u126 126)⟩,⟨⟨(R u65 Z849 65),Z6818,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7760 u94 94),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3601,(R (R Z5383 u26 26) u112 112)⟩,⟨⟨Z1079,Z7031,Z1079,Z1079⟩,Z2458,Z4159,(R (R (R Z5692 u102 102) u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5789 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1103,(R (R Z7043 u74 74) u94 94),Z1103,Z1103⟩,Z2467,(R Z4175 u120 120)⟩,⟨⟨(R u68 Z174 68),(R Z6118 u74 74),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1431 96),(R Z7254 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u53 Z2757 53),(R (R Z4486 u102 102) u112 112)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z6458 u31 31),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u4 Z1837 4),Z7498,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3181 u64 64),(R Z5132 u102 102)⟩,⟨⟨(R Z885 u26 26),(R Z6830 u31 31),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2207,Z7833,Z2207,Z2207⟩,Z3641,(R (R Z5395 u26 26) u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5827 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u31 31),(R Z7080 u74 74),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2599,(R (R Z4268 u26 26) u102 102)⟩,⟨⟨(R u78 Z262 78),Z6202,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1496 u94 94),(R Z7298 u31 31),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2878,(R Z4608 u120 120)⟩,⟨⟨(R u68 Z592 68),(R Z6582 u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7594 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z3357,(R (R Z5201 u26 26) u112 112)⟩,⟨⟨Z930,Z6904,Z930,Z930⟩,(R (R Z2266 u42 42) u60 60),Z3756,(R Z5426 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5958 u74 74),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,(R Z7158 u74 74),Z1195,Z1195⟩,Z2666,(R (R Z4312 u26 26) u127 127)⟩,⟨⟨(R u4 Z347 4),Z6298,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7412,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u121 Z2940 121),(R Z4656 u112 112)⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z6714,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u103 Z2022 103),(R Z7649 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3465,(R (R Z5296 u112 112) u126 126)⟩,⟨⟨(R u4 Z986 4),Z6934,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2334,Z3829,(R (R (R Z5508 u91 91) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6034,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1271 121),Z7196,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u117 Z2739 117),Z4391⟩,⟨⟨(R u1 Z392 1),Z6370,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1788 u39 39),(R Z7450 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u128 (R u124 Z3084 124) 128),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z6755 u31 31),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7718,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3575,(R (R Z5336 u26 26) u120 120)⟩,⟨⟨(R u53 Z1027 53),(R Z6983 u31 31),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2407,Z3882,(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5796 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,(R Z7051 u74 74),Z1118,Z1118⟩,(R Z2477 u64 64),(R Z4208 u102 102)⟩,⟨⟨(R u65 Z202 65),(R (R Z6134 u31 31) u74 74),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u124 Z1436 124),(R Z7261 u31 31),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u117 Z2786 117),(R (R Z4499 u102 102) u120 120)⟩,⟨⟨(R u4 Z554 4),Z6482,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1853 68),Z7509,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z3233 u31 31) u64 64),(R Z5168 u120 120)⟩,⟨⟨Z897,(R Z6845 u94 94),Z897,Z897⟩,Z2220,Z3671,(R (R (R Z5399 u26 26) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5837 u126 126) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z7107 u74 74),Z1167,Z1167⟩,(R Z2608 u122 122),(R Z4284 u26 26)⟩,⟨⟨(R u15 Z289 15),Z6224,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1509,Z7330,Z1509,Z1509⟩,(R Z2885 u64 64),(R Z4620 u127 127)⟩,⟨⟨(R u15 Z615 15),Z6606,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1939,(R Z7602 u31 31),Z1939,Z1939⟩,Z3376,Z5230⟩,⟨⟨(R Z964 u91 91),(R Z6908 u31 31),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u124 Z2276 124),Z3763,(R (R Z5477 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5974,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1207 u32 32),(R Z7167 u74 74),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u124 Z2706 124),(R Z4338 u91 91)⟩,⟨⟨(R u68 Z361 68),(R Z6310 u94 94),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1712,Z7428,Z1712,Z1712⟩,(R u121 Z2944 121),(R (R Z4669 u112 112) u127 127)⟩,⟨⟨(R u15 Z706 15),Z6725,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z2027 103),Z7676,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3471,(R Z5306 u127 127)⟩,⟨⟨(R u68 Z999 68),Z6940,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2346,Z3861,(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6046,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1316,Z7212,Z1316,Z1316⟩,(R u117 Z2743 117),Z4398⟩,⟨⟨(R u65 Z430 65),Z6402,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u103 Z1803 103),Z7466,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u128 (R u124 Z3096 124) 128),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6797 u31 31),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u121 Z2125 121),Z7725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3586,(R (R (R Z5356 u26 26) u102 102) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R Z6998 u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u15 Z2414 15),Z3886,(R (R Z5676 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5807 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z7069 u74 74),Z1125,Z1125⟩,(R u121 (R u117 Z2538 117) 121),(R Z4238 u120 120)⟩,⟨⟨(R u65 Z212 65),(R Z6150 u74 74),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1455,Z7275,Z1455,Z1455⟩,(R u53 Z2808 53),(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R u4 Z561 4),Z6502,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1860 68),(R (R Z7522 u31 31) u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3317,(R Z5179 u120 120)⟩,⟨⟨Z908,(R Z6889 u74 74),Z908,Z908⟩,Z2233,Z3726,(R (R Z5404 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1176,(R Z7116 u74 74),Z1176,Z1176⟩,Z2635,(R Z4292 u26 26)⟩,⟨⟨(R Z328 u79 79),Z6246,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1638 96),Z7350,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 Z2921 57),(R Z4636 u120 120)⟩,⟨⟨(R u78 Z634 78),Z6634,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1950,Z7619,Z1950,Z1950⟩,Z3412,(R (R Z5256 u102 102) u126 126)⟩,⟨⟨(R Z969 u91 91),Z6915,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2295,Z3786,(R (R (R Z5490 u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5990 u94 94),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 Z1216 96),(R Z7178 u94 94),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u53 Z2724 53),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u68 Z371 68),Z6326,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1741,(R Z7435 u31 31),Z1741,Z1741⟩,(R u57 Z3011 57),Z4674⟩,⟨⟨(R u15 Z712 15),(R Z6734 u74 74),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z2042,Z7685,Z2042,Z2042⟩,Z3495,(R (R Z5319 u26 26) u91 91)⟩,⟨⟨(R u68 Z1008 68),Z6956,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2351,Z3874,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6062 u94 94),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z7232,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R u117 Z2748 117),(R Z4408 u120 120)⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z6418,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u4 Z1822 4),Z7476,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z5080 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z6809 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z2167 106),(R (R Z7738 u31 31) u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3595,(R (R (R Z5361 u26 26) u102 102) u126 126)⟩,⟨⟨(R u117 Z1067 117),(R Z7007 u31 31),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z4143 u102 102),(R (R Z5686 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5819 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z7074 u74 74),Z1129,Z1129⟩,Z2576,(R Z4252 u127 127)⟩,⟨⟨(R u65 Z219 65),Z6182,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1472,Z7287,Z1472,Z1472⟩,(R u53 Z2821 53),(R Z4594 u112 112)⟩,⟨⟨(R u68 Z577 68),(R Z6546 u94 94),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1871,Z7575,Z1871,Z1871⟩,Z3351,(R (R Z5188 u120 120) u126 126)⟩,⟨⟨Z915,(R Z6898 u74 74),Z915,Z915⟩,Z2239,Z3737,(R (R Z5411 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5864 u120 120) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1180,(R (R Z7135 u74 74) u94 94),Z1180,Z1180⟩,Z2660,(R (R Z4307 u26 26) u126 126)⟩,⟨⟨(R u4 Z340 4),Z6270,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1649 96),(R Z7365 u31 31),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 Z2929 57),(R Z4648 u127 127)⟩,⟨⟨(R u78 Z682 78),Z6666,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z2012 103),Z7637,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z3418,(R Z5285 u112 112)⟩,⟨⟨(R u4 Z978 4),(R Z6923 u31 31),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2320,Z3806,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6006,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1248 57),Z7190,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2735 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u68 Z379 68),Z6350,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1765,Z7442,Z1765,Z1765⟩,(R u124 (R u121 Z3027 121) 124),(R Z4686 u126 126)⟩,⟨⟨(R u15 Z720 15),(R Z6746 u74 74),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2083,(R Z7702 u31 31),Z2083,Z2083⟩,Z3546,(R (R Z5328 u26 26) u102 102)⟩,⟨⟨(R u68 Z1015 68),Z6976,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2401,Z3878,Z5572⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6082,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1367 u31 31),Z7242,(R Z1367 u31 31),(R Z1367 u31 31)⟩,Z2753,(R Z4416 u126 126)⟩,⟨⟨(R u15 Z512 15),Z6440,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1831 4),Z7483,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5087 u26 26) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6820 u31 31),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7779 u31 31),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z3613,(R (R Z5389 u26 26) u127 127)⟩,⟨⟨Z1087,Z7034,Z1087,Z1087⟩,Z2459,(R Z4162 u112 112),(R (R Z5698 u102 102) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16804 ok16804)
