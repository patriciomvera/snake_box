import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s23784 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1035953267681312868) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1135009369001164858) (lf 15637749927) (lf 15637749927)) (node (lf 121510599237829) (lf 693636812295585814) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884832075870)) (node (node (lf 11476770955) (lf 1035926877187244060) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1022407285298987028) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 936856486981271620) (lf 69825498701911) (lf 69825498701911)) (lf 3342661)) (node (node (lf 83417800140907063963435012) (lf 1144040757645852700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139650795946142) (lf 127558584041576) (lf 139650795946142) (lf 139650795946142)) (lf 1958125) (lf 3408255)) (node (node (lf 2080563215) (lf 810743595539005486) (lf 2080563215) (lf 2080563215)) (node (lf 42336231399437) (lf 5534689832924518449166) (lf 42336231399437) (lf 42336231399437)) (lf 8389566549) (lf 1135002772535476270))) (node (node (node (lf 1597603) (lf 810734797835190300) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 963886874932985940) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 990874387702579222) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 79174300680324) (lf 927843783054671900) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025301) (lf 1022424877619511318) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321745) (lf 140751985426520) (lf 6510321745) (lf 6510321745)) (lf 3424599)) (node (node (lf 118207768879251) (lf 8486340030305348829214) (lf 118207768879251) (lf 118207768879251)) (node (lf 8412670170696942895236) (lf 1044959921408114758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389501029) (lf 102263507337244)) (node (node (lf 6509813789) (lf 954862083492184116) (lf 6509813789) (lf 6509813789)) (node (lf 100949364644900102929465358) (lf 1153006176531857422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800663) (lf 125353251864630))) (node (node (node (lf 1171591) (lf 837764092583575580) (lf 1171591) (lf 1171591)) (node (lf 1062946280693907620) (lf 9372081023002843512934) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348821) (lf 1044931881714122790) (lf 53332287348821) (lf 53332287348821)) (lf 3277077)) (node (node (lf 7600770206283894702214) (lf 138546787221532) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911276699) (lf 1022408385884373028) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 1153042464845299792) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359079)) (node (node (lf 12416393365) (lf 8486529181489698734110) (lf 12416393365) (lf 12416393365)) (node (lf 8486466154191170060422) (lf 127558583386206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 138547525812252)) (node (node (lf 55528894341157) (lf 139646433361974) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192777) (lf 1153040261392826382) (lf 62128917192777) (lf 62128917192777)) (lf 16577667257) (lf 113258757996620))) (node (node (node (lf 1384581) (lf 954858784151683100) (lf 1384581) (lf 1384581)) (node (lf 131404458762415) (lf 124803965763596) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960373571738) (lf 140750777352262) (lf 120960373571738) (lf 120960373571738)) (lf 3195173)) (node (node (lf 936845489248256140) (lf 1026938369496236060) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 434205) (lf 1044959919260631078) (lf 434205) (lf 434205)) (lf 62129454243941) (lf 3391859)) (node (node (lf 237595) (lf 8486340038001930223660) (lf 237595) (lf 237595)) (node (lf 14564270279) (lf 8117261023746805940236) (lf 14564270279) (lf 14564270279)) (lf 974947) (lf 837764097616855084)) (node (node (lf 30239724216359) (lf 9371900854828492554298) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 882806691967041556) (lf 1728707) (lf 1728707)) (lf 1024123) (lf 117656670437462)))) (node (node (node (node (lf 1204357) (lf 1144039658738401380) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1135020364117164108) (lf 12416589993) (lf 12416589993)) (node (lf 119311307415701) (lf 96767090343958) (lf 119311307415701) (lf 119311307415701)) (lf 1153061708850118846)) (node (node (lf 13624270987) (lf 102258474139676) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 124807321649172) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701855) (lf 990906279579582544) (lf 69825498701855) (lf 69825498701855)) (lf 3342663)) (node (node (lf 99516071190675) (lf 6862963501421172195358) (lf 99516071190675) (lf 99516071190675)) (node (lf 14161584323) (lf 124809066823768) (lf 14161584323) (lf 14161584323)) (lf 1958115) (lf 3539327)) (node (node (lf 52228882882575) (lf 8486340039101441851438) (lf 52228882882575) (lf 52228882882575)) (node (lf 51132458639373) (lf 6124994650483552600078) (lf 51132458639373) (lf 51132458639373)) (lf 7852433461) (lf 954862085975212084))) (node (node (node (lf 172037) (lf 927828389891653660) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1026938369496318038) (lf 1417261) (lf 1417261)) (node (lf 103367511432038389123694614) (lf 140749300776986) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178765)) (node (node (lf 43433863667727) (lf 1026922976333217820) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 1022438071759241238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843875) (lf 8117540277710028996676) (lf 843875) (lf 843875)) (lf 3277145)) (node (node (lf 963853893275631750) (lf 927828389892030494) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 47834058006599) (lf 124808529166416) (lf 47834058006599) (lf 47834058006599)) (lf 7315497005) (lf 113258757996572)) (node (node (lf 794641) (lf 1144013269855109172) (lf 794641) (lf 794641)) (node (lf 1071971074416656582) (lf 96766553473038) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7986667575) (lf 102263507484730))) (node (node (node (lf 204817) (lf 963864884028997660) (lf 204817) (lf 204817)) (node (lf 1062946280693858444) (lf 1022399588180606988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691792317210304249880) (lf 114361558761552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227927)) (node (node (lf 1140973581) (lf 1026933971449659420) (lf 1140973581) (lf 1140973581)) (node (lf 104466155389082) (lf 1022425978070679588) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892455) (lf 140751984640088) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 85231410240267290920763402) (lf 1134993975838375966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4899528773) (lf 639588119208902668) (lf 4899528773) (lf 4899528773)) (lf 17114718439) (lf 86870478913566)) (node (node (lf 125905692565667) (lf 1035930175722324026) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912791167120) (lf 828744804740546580) (lf 114912791167120) (lf 114912791167120)) (lf 16443580601) (lf 125353251864652))) (node (node (node (lf 1646737) (lf 1035923578652311580) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1022399588314824718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 68725987057749) (lf 1044949474571255888) (lf 68725987057749) (lf 68725987057749)) (lf 3440943)) (node (node (lf 1812127763) (lf 1144031961552699420) (lf 1812127763) (lf 1812127763)) (node (lf 1024029) (lf 124808529838160) (lf 1024029) (lf 1024029)) (lf 13282128667113555558440) (lf 3252619)) (node (node (lf 1946329101) (lf 94564443062316) (lf 1946329101) (lf 1946329101)) (node (lf 15638012101) (lf 972874285931233292) (lf 15638012101) (lf 15638012101)) (lf 2007267) (lf 94566926254124)) (node (node (lf 127005338427555) (lf 9298122885732774887482) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132995624981) (lf 1044936278552674324) (lf 51132995624981) (lf 51132995624981)) (lf 14020088513050675347548) (lf 1135024762768031830)))) (node (node (node (node (lf 1204359) (lf 1144040758250029158) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 126450683084876) (lf 3154485291) (lf 3154485291)) (node (lf 8117540287063797563540) (lf 104463671738390) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249067261)) (node (node (lf 1155085) (lf 117653515976732) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 1022435872601735188) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825364353055) (lf 990910677626093656) (lf 69825364353055) (lf 69825364353055)) (lf 3359055)) (node (node (lf 7822230218758660702340) (lf 810734800788160542) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 55531042021443) (lf 1022435875822960708) (lf 55531042021443) (lf 55531042021443)) (lf 1859755) (lf 94566925828124)) (node (node (lf 105014032031887) (lf 9371972905825460846638) (lf 105014032031887) (lf 105014032031887)) (node (lf 1695823) (lf 7969669057857863204878) (lf 1695823) (lf 1695823)) (lf 2007221) (lf 98964972896308))) (node (node (node (lf 1220741) (lf 1026907583170199580) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 1144039658134208608) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 1153042461221421082) (lf 119311441649815) (lf 119311441649815)) (lf 3326221)) (node (node (lf 96216999387275) (lf 1144016568389681180) (lf 96216999387275) (lf 96216999387275)) (node (lf 1396180759362289686) (lf 124806919045146) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1859747) (lf 1153035867104346182) (lf 1859747) (lf 1859747)) (lf 3408225)) (node (node (lf 204823) (lf 927828392173748254) (lf 204823) (lf 204823)) (node (lf 98531217821732469624815622) (lf 140752723771472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 138554371768492) (lf 6442680327)) (node (node (lf 11476967587) (lf 1035930175722176566) (lf 11476967587) (lf 11476967587)) (node (lf 1071971074416623758) (lf 104463134867470) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114783975) (lf 963872583899070522))) (node (node (node (lf 598041) (lf 94565516541980) (lf 598041) (lf 598041)) (node (lf 1360147563759878182) (lf 124806382059532) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14564368537) (lf 12752126046) (lf 14564368537) (lf 14564368537)) (lf 3195163)) (node (node (lf 5435957261) (lf 963886874261880860) (lf 5435957261) (lf 5435957261)) (node (lf 483373) (lf 140752723410980) (lf 483373) (lf 483373)) (lf 108203214782563297027211302) (lf 3506539)) (node (node (lf 102815008776331) (lf 9297942734051098345516) (lf 102815008776331) (lf 102815008776331)) (node (lf 5436416069) (lf 855765302456254476) (lf 5436416069) (lf 5436416069)) (lf 17114718383) (lf 86870479077406)) (node (node (lf 125906229469349) (lf 927843784262795322) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 7674539170375017906196) (lf 5839167571) (lf 5839167571)) (lf 17248755897) (lf 113258623926350))) (node (node (node (lf 7379454317793767374980) (lf 98959670804508) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 124806382075918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 140751985311832) (lf 68725987057693) (lf 68725987057693)) (lf 3473719)) (node (node (lf 14161191059) (lf 138546787385372) (lf 14161191059) (lf 14161191059)) (node (lf 105015911243935) (lf 17181311075) (lf 105015911243935) (lf 105015911243935)) (lf 15638241481) (lf 3375485)) (node (node (lf 6241361933) (lf 954857685445673004) (lf 6241361933) (lf 6241361933)) (node (lf 1663051) (lf 104463000649740) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 94566926385196)) (node (node (lf 1035923583015338118) (lf 102262098362426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 936830092662407188) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609204256988) (lf 126452897726560)))) (node (node (node (node (lf 1335435) (lf 1144052852743716988) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 9298122896727891165262) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834291348) (lf 8117504223624242528278) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 7516635164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 1022401787874983958) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018385) (lf 108864402604102) (lf 53332690018385) (lf 53332690018385)) (lf 3490127)) (node (node (lf 47832447000599) (lf 837756397210255390) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681115941660810297348) (lf 140752723673156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584194661) (lf 98964972404764)) (node (node (lf 104464276209806) (lf 927840484519936052) (lf 104464276209806) (lf 104464276209806)) (node (lf 52232238784527) (lf 792718206342217742) (lf 52232238784527) (lf 52232238784527)) (lf 16443547861) (lf 113258623778870))) (node (node (node (lf 122887) (lf 1144001175226662940) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 139646433362016) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108004270019068054) (lf 882806693040783396) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260687)) (node (node (lf 113810124955787) (lf 6443073564) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622745) (lf 1022435873004388378) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280612) (lf 8117540284307098763344) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391845)) (node (node (lf 729113) (lf 1026907583170740254) (lf 729113) (lf 729113)) (node (lf 127007486173379) (lf 1044959922616074328) (lf 127007486173379) (lf 127007486173379)) (lf 7584211023) (lf 126452897726492)) (node (node (lf 8338730055520019054755) (lf 7516979254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434573) (lf 8117504219226196017166) (lf 62127843434573) (lf 62127843434573)) (lf 17249001689) (lf 102263641997370))) (node (node (node (lf 1384583) (lf 95661135872028) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 1022425976460066828) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832722075) (lf 1044942877501489220) (lf 14832722075) (lf 14832722075)) (lf 3211553)) (node (node (lf 14026940559) (lf 116555749425180) (lf 14026940559) (lf 14026940559)) (node (lf 8389091381) (lf 1022424878693253158) (lf 8389091381) (lf 8389091381)) (lf 9076870068535266394278) (lf 3441009)) (node (node (lf 12550627467) (lf 94565516623916) (lf 12550627467) (lf 12550627467)) (node (lf 7047094345) (lf 1153002877862707212) (lf 7047094345) (lf 7047094345)) (lf 1657386792662171728) (lf 1144001175831429150)) (node (node (lf 8412526037914533249156) (lf 9371873833230728282170) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916691) (lf 101166882127892) (lf 14295916691) (lf 14295916691)) (lf 1153056760913395896) (lf 1135020364721520718))) (node (node (node (lf 2885787659) (lf 954862082686615580) (lf 2885787659) (lf 2885787659)) (node (lf 97318457409680) (lf 1022435872199081998) (lf 97318457409680) (lf 97318457409680)) (node (lf 68725718491165) (lf 140753059053672) (lf 68725718491165) (lf 68725718491165)) (lf 3350935)) (node (node (lf 12013756563) (lf 1135032458745249820) (lf 12013756563) (lf 12013756563)) (node (lf 105015844126878) (lf 124807724597316) (lf 105015844126878) (lf 105015844126878)) (lf 909387) (lf 3473789)) (node (node (lf 1302559) (lf 1135001672419639340) (lf 1302559) (lf 1302559)) (node (lf 13893197963) (lf 1153040261258608652) (lf 13893197963) (lf 13893197963)) (lf 1728691) (lf 837765197128482862)) (node (node (lf 7046766629) (lf 9371972912422530613306) (lf 7046766629) (lf 7046766629)) (node (lf 121510599237843) (lf 140747421237268) (lf 121510599237843) (lf 121510599237843)) (lf 2089087) (lf 139646433230853))))) (node (node (node (node (node (lf 548875) (lf 125353251962980) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 1144016568390123578) (lf 11879653541) (lf 11879653541)) (node (lf 134705007239381) (lf 1153006177068728342) (lf 134705007239381) (lf 134705007239381)) (lf 141304358953151)) (node (node (lf 13624254603) (lf 98963563118620) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 1022408384810631188) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001951) (lf 972885284000301124) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 138546787516444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 17181728952) (lf 1597507) (lf 1597507)) (lf 1941731) (lf 3441023)) (node (node (lf 6375596055) (lf 837765193303277614) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140421) (lf 5682263785514463297550) (lf 51132727140421) (lf 51132727140421)) (lf 8389566517) (lf 1144009971924451374))) (node (node (node (lf 7158066364012550996100) (lf 86865042718748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1135023662652194900) (lf 11745452171) (lf 11745452171)) (node (lf 52232641372183) (lf 140747555454998) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 94567463469188) (lf 954865381221548060) (lf 94567463469188) (lf 94567463469188)) (node (lf 828761849185206420) (lf 1022425977131155478) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288977) (lf 17181425758) (lf 6510288977) (lf 6510288977)) (lf 3178841)) (node (node (lf 118208171532435) (lf 837756399626174494) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276495052932) (lf 140752723689542) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315693645) (lf 102263641554972)) (node (node (lf 794655) (lf 963869282746941492) (lf 794655) (lf 794655)) (node (lf 114912858300559) (lf 104465416962062) (lf 114912858300559) (lf 114912858300559)) (lf 8523800631) (lf 8926396470))) (node (node (node (lf 1237127) (lf 94563100622876) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1144052852273938544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103971162662587912732344344) (lf 140749300875302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326229)) (node (node (lf 7600842263877932630150) (lf 139646433067036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015911211163) (lf 124806382256164) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 140751447769168) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424615)) (node (node (lf 14563877013) (lf 1026907583976079390) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489772093574) (lf 17181728862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735119) (lf 139646903238684)) (node (node (lf 88253503491431971867082756) (lf 1144052852273938486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62128917192721) (lf 990869989656068110) (lf 62128917192721) (lf 62128917192721)) (lf 17248985321) (lf 116557158711372))) (node (node (node (lf 1646725) (lf 963865983540641820) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1044959917515800588) (lf 131403519221903) (lf 131403519221903)) (node (lf 14094516378) (lf 972891880533196880) (lf 14094516378) (lf 14094516378)) (lf 3227941)) (node (node (lf 1204243) (lf 1035945568885194780) (lf 1204243) (lf 1204243)) (node (lf 1024053) (lf 140752723427366) (lf 1024053) (lf 1024053)) (lf 62129454243913) (lf 3424627)) (node (node (lf 6241361947) (lf 837764096207568940) (lf 6241361947) (lf 6241361947)) (node (lf 15638012103) (lf 1153006176397639692) (lf 15638012103) (lf 15638012103)) (lf 679987) (lf 94566926090284)) (node (node (lf 30239724199971) (lf 963872581281824826) (lf 30239724199971) (lf 30239724199971)) (node (lf 1728659) (lf 936849887495585812) (lf 1728659) (lf 1728659)) (lf 1040507) (lf 117656804655190)))) (node (node (node (node (lf 1335429) (lf 126452897808486) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 116554675683404) (lf 15637815465) (lf 15637815465)) (node (lf 134704738771093) (lf 140749300744214) (lf 134704738771093) (lf 134704738771093)) (lf 140754603131070)) (node (node (lf 11476885643) (lf 5100716060) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 1022424877485293588) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418639) (lf 114361558089808) (lf 69825364418639) (lf 69825364418639)) (lf 3391821)) (node (node (lf 117110136283283) (lf 774706003769131038) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 127558584090728) (lf 14161600707) (lf 14161600707)) (lf 1958091) (lf 86870344319004)) (node (node (lf 10551960965571011592206) (lf 837765195719196718) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947140) (lf 792716007318929422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2072821) (lf 98964972765236))) (node (node (node (lf 303109) (lf 954849988058529820) (lf 303109) (lf 303109)) (node (lf 3020251149) (lf 117655261151318) (lf 3020251149) (lf 3020251149)) (node (lf 119311441748167) (lf 104463940173850) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 81604190059559036492267526) (lf 1035930175722176540) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098977826827436180) (lf 124804636852246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876195) (lf 990899676470018116) (lf 1876195) (lf 1876195)) (lf 3342681)) (node (node (lf 963857191877664902) (lf 86867861667870) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 56630687948871) (lf 114357464449104) (lf 56630687948871) (lf 56630687948871)) (lf 16980484325) (lf 116557158711324)) (node (node (lf 10625756948515482959888) (lf 9372080995515052818484) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 936862535504150670) (lf 140749300678670) (lf 936862535504150670) (lf 936862535504150670)) (lf 2089207) (lf 102263641702458))) (node (node (node (lf 335889) (lf 94564442800156) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1022401787203895308) (lf 1433647) (lf 1433647)) (node (lf 14564384981) (lf 127555698294888) (lf 14564384981) (lf 14564384981)) (lf 3277079)) (node (node (lf 139279) (lf 113257214492700) (lf 139279) (lf 139279)) (node (lf 102816283967642) (lf 1022431475628900388) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273252903) (lf 140752253075548) (lf 57731273252903) (lf 57731273252903)) (lf 3359083)) (node (node (lf 10404098780955983101962) (lf 1144001175227334686) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5436416071) (lf 5682263784414951669772) (lf 5436416071) (lf 5436416071)) (lf 16040911055) (lf 927828393717252126)) (node (node (lf 125906229436579) (lf 102262098198586) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027440272) (lf 675621314274443284) (lf 14027440272) (lf 14027440272)) (lf 16443449529) (lf 138547391594572))) (node (node (node (lf 1384601) (lf 95665028186140) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1022401787338113038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332555767837) (lf 140751448440912) (lf 53332555767837) (lf 53332555767837)) (lf 3457327)) (node (node (lf 10134659219) (lf 125351037239324) (lf 10134659219) (lf 10134659219)) (node (lf 3557138461) (lf 124809066709080) (lf 3557138461) (lf 3557138461)) (lf 15638257893) (lf 3449251)) (node (node (lf 237589) (lf 1035922479140929580) (lf 237589) (lf 237589)) (node (lf 14564335817) (lf 990888684440748044) (lf 14564335817) (lf 14564335817)) (lf 2007251) (lf 94567060471852)) (node (node (lf 783718705347707014) (lf 9371909862027747311674) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 46734814781461) (lf 1153029266679037972) (lf 46734814781461) (lf 46734814781461)) (lf 141304224719085) (lf 125353251864672)))) (node (node (node (node (lf 1335431) (lf 138547391594608) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 138546787385420) (lf 3959791659) (lf 3959791659)) (node (lf 9003002018649834406036) (lf 140750240268310) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249059068)) (node (node (lf 42334217805837) (lf 6442893340) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1022438071625023508) (lf 1482805) (lf 1482805)) (node (lf 12913153249393488019486) (lf 1044956072177893468) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408207)) (node (node (lf 954862087049461892) (lf 810734801861902366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042086981) (lf 1022438074846249028) (lf 55531042086981) (lf 55531042086981)) (lf 1663147) (lf 94567060045852)) (node (node (lf 105014031999119) (lf 837768493180338228) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535523139599) (lf 8117243010447808053262) (lf 44535523139599) (lf 44535523139599)) (lf 16980549861) (lf 1135006071070359604))) (node (node (node (lf 1351813) (lf 1035914782559158300) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 126451354222688) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804250415255) (lf 140747823890458) (lf 135804250415255) (lf 135804250415255)) (lf 3162383)) (node (node (lf 96217938927759) (lf 113254932774940) (lf 96217938927759) (lf 96217938927759)) (node (lf 1396180759362191382) (lf 1022424877887946778) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1876069) (lf 972886377472131142) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 5972893719) (lf 954849988864278558) (lf 5972893719) (lf 5972893719)) (node (lf 98531217821735768226848774) (lf 140751448006736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 9060483100)) (node (node (lf 12013838499) (lf 102262098051126) (lf 12013838499) (lf 12013838499)) (node (lf 1071970524325265550) (lf 140750240202766) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783959) (lf 102263641866298))) (node (node (node (lf 79791760605869320014184452) (lf 1135001672419213340) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1360147563759878158) (lf 124806918930444) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 977398781112287384) (lf 17181425840) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244315)) (node (node (lf 663569) (lf 116554675683356) (lf 663569) (lf 663569)) (node (lf 483357) (lf 124806382272550) (lf 483357) (lf 483357)) (lf 128108608413863) (lf 3285391)) (node (node (lf 10671579275) (lf 6862999537914772619308) (lf 10671579275) (lf 10671579275)) (node (lf 5973286981) (lf 7674512144379207122956) (lf 5973286981) (lf 5973286981)) (lf 16040714415) (lf 86870344990750)) (node (node (lf 125906229502117) (lf 8486430117691059191866) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 8117261028144852451348) (lf 14430150867) (lf 14430150867)) (lf 15638143161) (lf 113258758144078))) (node (node (node (lf 1138699) (lf 837768490630152220) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 1022424877082640398) (lf 97318524526737) (lf 97318524526737)) (node (lf 68725718556749) (lf 120958090985564) (lf 68725718556749) (lf 68725718556749)) (lf 3391803)) (node (node (lf 10403111059) (lf 139646433230876) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866543) (lf 17181728944) (lf 140200551866543) (lf 140200551866543)) (lf 15638241449) (lf 3391869)) (node (node (lf 761885) (lf 9371900847131911159852) (lf 761885) (lf 761885)) (node (lf 5302231115) (lf 882782499087351820) (lf 5302231115) (lf 5302231115)) (lf 2023603) (lf 1135001673023848492)) (node (node (lf 1384489) (lf 1135009369001033786) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 1153035863748902932) (lf 51132995510293) (lf 51132995510293)) (lf 140754468897004) (lf 8926396512)))) (node (node (node (node (lf 1597579) (lf 1144052852877934716) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 113257214640206) (lf 12550774955) (lf 12550774955)) (node (lf 1761367) (lf 936831192174034966) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 81000834017453136398098436) (lf 138546787041308) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 99517816152213) (lf 1022408384944848918) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338137) (lf 972891881472720976) (lf 6510338137) (lf 6510338137)) (lf 3424597)) (node (node (lf 47832447049751) (lf 7822257243650597011486) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377182403) (lf 1022431477910601798) (lf 125908377182403) (lf 125908377182403)) (lf 8389533805) (lf 98965106622492)) (node (node (lf 104464276177038) (lf 98962489573428) (lf 104464276177038) (lf 104464276177038)) (node (lf 52232104534031) (lf 855768601125404686) (lf 52232104534031) (lf 52232104534031)) (lf 16443547829) (lf 116557158711350))) (node (node (node (lf 188423) (lf 783720896249823260) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1144052852273938528) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108004270018969750) (lf 936849888569327652) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178773)) (node (node (lf 113811198697611) (lf 125351037075484) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716906541208) (lf 1022438072027676698) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598382910851810972958756) (lf 972891875030270032) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424613)) (node (node (lf 10268893333) (lf 86868935573534) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 140752723837016) (lf 127008023109831) (lf 127008023109831)) (lf 7584210991) (lf 8926396444)) (node (node (lf 1351717) (lf 1144039658134208566) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 936826794127523854) (lf 62128917192783) (lf 62128917192783)) (lf 17249001657) (lf 1135009369605242938))) (node (node (node (lf 1646727) (lf 837765192095219740) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 1022431474018287628) (lf 105015240155303) (lf 105015240155303)) (node (lf 14765670602) (lf 140750643134532) (lf 14765670602) (lf 14765670602)) (lf 3244321)) (node (node (lf 11879456909) (lf 1135023662652096540) (lf 11879456909) (lf 11879456909)) (node (lf 8389091373) (lf 1022425978204897318) (lf 8389091373) (lf 8389091373)) (lf 9076843046387410583718) (lf 3457393)) (node (node (lf 837756402512576650) (lf 7822257251347178405932) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7047159881) (lf 855766401967898636) (lf 7047159881) (lf 7047159881)) (lf 974965) (lf 783720902088310828)) (node (node (lf 8412526040113556504708) (lf 954865382027067450) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761491) (lf 936845489449074708) (lf 1761491) (lf 1761491)) (lf 1108019664322756792) (lf 1144027564110495822))) (node (node (node (lf 1812062219) (lf 963869282075574300) (lf 1812062219) (lf 1812062219)) (node (lf 97318457376912) (lf 124804099981326) (lf 97318457376912) (lf 97318457376912)) (node (lf 16980353237) (lf 114361961480272) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 14161240211) (lf 1144039658134208540) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044462) (lf 124807858815046) (lf 139650796044462) (lf 139650796044462)) (lf 909355) (lf 3506557)) (node (node (lf 2080595991) (lf 9371972904725949218860) (lf 2080595991) (lf 2080595991)) (node (lf 1663171) (lf 990868890144440332) (lf 1663171) (lf 1663171)) (lf 1108019663920054450) (lf 95666437718062)) (node (node (lf 11342766245) (lf 1035930176393625658) (lf 11342766245) (lf 11342766245)) (node (lf 119311307530437) (lf 792718206879088662) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902529118) (lf 139646903238752))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135032459349426276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (node (lf 121510599237781) (lf 104465417027606) (lf 121510599237781) (lf 121510599237781)) (lf 141304358887615)) (node (node (lf 10403045515) (lf 1135006070465789980) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 124806382125076) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 990899682509815876) (lf 69825498701903) (lf 69825498701903)) (lf 3227975)) (node (node (lf 83418980840614172431630340) (lf 139646433361948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4765294659) (lf 124807724646468) (lf 4765294659) (lf 4765294659)) (lf 1941707) (lf 3473791)) (node (node (lf 6375596047) (lf 837765194645454894) (lf 6375596047) (lf 6375596047)) (node (lf 44535388872717) (lf 666610816484802574) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565) (lf 98964972421172))) (node (node (node (lf 1089541) (lf 837756396002066460) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 1144030862041153620) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151174) (lf 990888685380272154) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681)) (node (node (lf 94567664820356) (lf 963872580610506780) (lf 94567664820356) (lf 94567664820356)) (node (lf 1098979476296319140) (lf 1022431474689376278) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12986944728738600517712) (lf 936856480941473860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211609)) (node (node (lf 711652314142883974) (lf 9297996769550045495326) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1026937276696404100) (lf 1022435876628267088) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7315693613) (lf 8926101532)) (node (node (lf 794653) (lf 98963563479092) (lf 794653) (lf 794653)) (node (lf 114912858267791) (lf 936845489046421518) (lf 114912858267791) (lf 114912858267791)) (lf 7986798679) (lf 138547391594550))) (node (node (node (lf 1368199) (lf 927836086473162780) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 1022395190134030348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691760790363645214744) (lf 936853187238428710) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162391)) (node (node (lf 7600842271574514024582) (lf 963883575726948380) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104466155454634) (lf 124806919127076) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003056068993060733092) (lf 990910671586295896) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457383)) (node (node (lf 14564139161) (lf 9371972897029367824414) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489704943750) (lf 140753059471464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735087) (lf 139647037456412)) (node (node (lf 88255274378863047984037892) (lf 927843783054819386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027440328) (lf 140747018584078) (lf 14027440328) (lf 14027440328)) (lf 17248985305) (lf 117656670355532))) (node (node (node (lf 1253521) (lf 95663954444316) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 140752723214348) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810525) (lf 990906279042711632) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 1543675923) (lf 117655261069340) (lf 1543675923) (lf 1543675923)) (node (lf 368669) (lf 15235219632) (lf 368669) (lf 368669)) (lf 62129454243881) (lf 3473779)) (node (node (lf 1946378261) (lf 9297996777246626889772) (lf 1946378261) (lf 1946378261)) (node (lf 14027399365) (lf 882802293383659532) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586) (lf 954857687928700972)) (node (node (lf 56628540203047) (lf 8486466146488078221370) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 972878684514615316) (lf 1744981) (lf 1744981)) (lf 1007675) (lf 117656670568534)))) (node (node (node (node (lf 1597573) (lf 1135033558861054054) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 117654187327564) (lf 15637881001) (lf 15637881001)) (node (lf 121510330671253) (lf 936849887629803542) (lf 121510330671253) (lf 121510330671253)) (lf 140754603065534)) (node (node (lf 13624369291) (lf 113254932594716) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1022425976996937748) (lf 12550824099) (lf 12550824099)) (node (lf 52232641437727) (lf 1044949475108126800) (lf 52232641437727) (lf 52232641437727)) (lf 3457357)) (node (node (lf 810731505810817156) (lf 9297933719155262193694) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8338874188302428700867) (lf 1022425980218163268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958059) (lf 86870478536732)) (node (node (lf 87421577519247) (lf 9371783754641110941742) (lf 87421577519247) (lf 87421577519247)) (node (lf 100344827885064449117683724) (lf 828744804337893390) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2007269) (lf 1026919680013271092))) (node (node (node (lf 565253) (lf 963857187447488540) (lf 565253) (lf 565253)) (node (lf 3020201997) (lf 1135024762163822678) (lf 3020201997) (lf 3020201997)) (node (lf 119311441748119) (lf 8117504225823265783834) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 81605370651179753903570950) (lf 102262098051100) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098979476296204436) (lf 1044959918186889238) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1892579) (lf 140750642462788) (lf 1892579) (lf 1892579)) (lf 3277151)) (node (node (lf 963857191810515078) (lf 7896134291938117009438) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98530627489893313900199942) (lf 1044959922079203408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676909) (lf 116557292929052)) (node (node (lf 2617548835) (lf 102261024309302) (lf 2617548835) (lf 2617548835)) (node (lf 8781587041621250719886) (lf 936849887092932622) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023655) (lf 927843786880041018))) (node (node (node (lf 598033) (lf 1026915279751708700) (lf 598033) (lf 598033)) (node (lf 25841409253391) (lf 1022407284762116108) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384969) (lf 17181376688) (lf 14564384969) (lf 14564384969)) (lf 3326231)) (node (node (lf 5435957263) (lf 1135020364117164060) (lf 5435957263) (lf 5435957263)) (node (lf 855786745484361882) (lf 1022435873675477028) (lf 855786745484361882) (lf 855786745484361882)) (lf 108203214782563847118798918) (lf 3391851)) (node (node (lf 102815008776339) (lf 9372080983420424912926) (lf 102815008776339) (lf 102815008776339)) (node (lf 5973286983) (lf 792714907673067532) (lf 5973286983) (lf 5973286983)) (lf 16040911023) (lf 963857190602063902)) (node (node (lf 99517413531813) (lf 1135009369000869946) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912791167120) (lf 792718206744870932) (lf 114912791167120) (lf 114912791167120)) (lf 17248887001) (lf 139647037456460))) (node (node (node (lf 1646745) (lf 1135002771930857500) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1022407284896333838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 68725987057741) (lf 990910677089222744) (lf 68725987057741) (lf 68725987057741)) (lf 3522863)) (node (node (lf 10403094675) (lf 126450683084828) (lf 10403094675) (lf 10403094675)) (node (lf 8389042205) (lf 11811971166) (lf 8389042205) (lf 8389042205)) (lf 15638257865) (lf 3187075)) (node (node (lf 6241361941) (lf 1144008871808434220) (lf 6241361941) (lf 6241361941)) (node (lf 15638077641) (lf 140749300662284) (lf 15638077641) (lf 15638077641)) (lf 2007219) (lf 1026915281966759980)) (node (node (lf 8486285992611741450374) (lf 1026922976333529146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51133264076869) (lf 7969930269934786052116) (lf 51133264076869) (lf 51133264076869)) (lf 141304224719069) (lf 125353386082400)))) (node (node (node (node (lf 1597575) (lf 139646903238768) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 963883576398102606) (lf 3959808043) (lf 3959808043)) (node (lf 9002984002601856041108) (lf 882787996645490710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260675)) (node (node (lf 80999653353768227677749252) (lf 125351036895260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 1044959918052671508) (lf 3557072917) (lf 3557072917)) (node (lf 53332690051161) (lf 140752253812828) (lf 53332690051161) (lf 53332690051161)) (lf 3440975)) (node (node (lf 954862087250813060) (lf 9297969747952281223198) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926090784102505085681668) (lf 124807723860036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1071986468854513834) (lf 95666437472284)) (node (node (lf 87421510402190) (lf 8486340042399976734772) (lf 87421510402190) (lf 87421510402190)) (node (lf 52232238784583) (lf 675618015739559950) (lf 52232238784583) (lf 52232238784583)) (lf 16980549845) (lf 102263507337270))) (node (node (node (lf 1613957) (lf 86868935032860) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 1144040757645852768) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068102) (lf 104465417142308) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211535)) (node (node (lf 113810124972175) (lf 116553870311452) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512780695877238806) (lf 1022425977399590938) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139018789) (lf 990900775981645894) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 204821) (lf 963857188119035934) (lf 204821) (lf 204821)) (node (lf 127007486189767) (lf 1022438076188426328) (lf 127007486189767) (lf 127007486189767)) (lf 7584211047) (lf 125353386082332)) (node (node (lf 12013854883) (lf 139646433067062) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 891790797853736974) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 1026922978548154426))) (node (node (node (lf 1187975) (lf 1144008871808172060) (lf 1187975) (lf 1187975)) (node (lf 1360147563759845390) (lf 124807321583628) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14832787659) (lf 936856486444400708) (lf 14832787659) (lf 14832787659)) (lf 3490079)) (node (node (lf 9731956877) (lf 1026937269984591900) (lf 9731956877) (lf 9731956877)) (node (lf 1024059) (lf 124806919143462) (lf 1024059) (lf 1024059)) (lf 135805189808295) (lf 3375473)) (node (node (lf 12550660251) (lf 9371756731943835041836) (lf 12550660251) (lf 12550660251)) (node (lf 7047028805) (lf 8117234002149041668108) (lf 7047028805) (lf 7047028805)) (lf 13577312605488510992464) (lf 86870479208478)) (node (node (lf 6641602578041397330052) (lf 927843785336537146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1745107) (lf 1153006176934510612) (lf 1745107) (lf 1745107)) (lf 1153056760913527000) (lf 113258624057422))) (node (node (node (lf 1006739467) (lf 98961147199516) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 1022425976594284558) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51132995575837) (lf 140752253747292) (lf 51132995575837) (lf 51132995575837)) (lf 3473723)) (node (node (lf 12013723795) (lf 1035953265466703900) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866527) (lf 17181311099) (lf 140200551866527) (lf 140200551866527)) (lf 1049465172316979368) (lf 3416479)) (node (node (lf 1946329101) (lf 1026915279752134700) (lf 1946329101) (lf 1946329101)) (node (lf 13893198019) (lf 936825694615896076) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 1144008872278605868)) (node (node (lf 2751782949) (lf 1144016568389992506) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726248130400632900) (lf 972858889681436692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754468896988) (lf 9060614240)))) (node (node (node (node (lf 1335443) (lf 774706000279355420) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 1135020364117311566) (lf 11611234443) (lf 11611234443)) (node (lf 52232775721031) (lf 1153035863883120662) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 95117487743115) (lf 139646432886812) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973625493) (lf 124806919012374) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338129) (lf 114361960742992) (lf 6510338129) (lf 6510338129)) (lf 3473749)) (node (node (lf 84022336846697872777953286) (lf 7896044219945569435678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 954873085387358340) (lf 1022435875957178438) (lf 954873085387358340) (lf 954873085387358340)) (lf 7584194637) (lf 8925921308)) (node (node (lf 855771350710796430) (lf 927840485727911988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 52232104501263) (lf 8117261024846317568014) (lf 52232104501263) (lf 52232104501263)) (lf 16443416757) (lf 117656670355510))) (node (node (node (lf 319495) (lf 810742494416699420) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 9371981942711529554020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 101166882275366) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195157)) (node (node (lf 113811198828687) (lf 126450682920988) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 1044959918455324698) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 1153040265822011472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)) (node (node (lf 12416393367) (lf 1134993975838244894) (lf 12416393367) (lf 12416393367)) (node (lf 7896134315035445444742) (lf 1044959922884509788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735143) (lf 9060614172)) (node (node (lf 55528357437477) (lf 1135033558256894006) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192781) (lf 1153035863346249742) (lf 62128917192781) (lf 62128917192781)) (lf 16577798361) (lf 1135009369739460666))) (node (node (node (lf 1187973) (lf 95662612267036) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 1022435872064864268) (lf 97318524477583) (lf 97318524477583)) (node (lf 14765670554) (lf 936857585956028486) (lf 14765670554) (lf 14765670554)) (lf 3277089)) (node (node (lf 14026940557) (lf 1144030862041055260) (lf 14026940557) (lf 14026940557)) (node (lf 8389091357) (lf 1022431475763118118) (lf 8389091357) (lf 8389091357)) (lf 9076870067985174806694) (lf 3482023)) (node (node (lf 1946378261) (lf 7896044227642150830124) (lf 1946378261) (lf 1946378261)) (node (lf 13490512069) (lf 675616916227932172) (lf 13490512069) (lf 13490512069)) (lf 958563) (lf 810742499852582956)) (node (node (lf 8412526040113757855876) (lf 8412670162993851039802) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430134467) (lf 990888684977618964) (lf 14430134467) (lf 14430134467)) (lf 1153056760108089528) (lf 116557158940756))) (node (node (node (lf 9597722763) (lf 98962489376796) (lf 9597722763) (lf 9597722763)) (node (lf 97318323159184) (lf 1044959917650018318) (lf 97318323159184) (lf 97318323159184)) (node (lf 16913244372) (lf 118760007991384) (lf 16913244372) (lf 16913244372)) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 126451354222620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796044446) (lf 124808529903696) (lf 139650796044446) (lf 139650796044446)) (lf 614443) (lf 3359103)) (node (node (lf 2080595983) (lf 9371981911925203976236) (lf 2080595983) (lf 2080595983)) (node (lf 1663115) (lf 1153042460281896972) (lf 1663115) (lf 1663115)) (lf 2007157) (lf 963865986695086126)) (node (node (lf 11879653543) (lf 9298194943326812946490) (lf 11879653543) (lf 11879653543)) (node (lf 119311307530389) (lf 855768601662275606) (lf 119311307530389) (lf 119311307530389)) (lf 1720444884832141422) (lf 139647037456480))))) (node (node (node (node (node (lf 1138821) (lf 1144039658604183652) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 113256140750924) (lf 15637749925) (lf 15637749925)) (node (lf 134704738771141) (lf 936845489583292438) (lf 134704738771141) (lf 134704738771141)) (lf 140754603131118)) (node (node (lf 11476787339) (lf 1144013269854748700) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 124806918995988) (lf 12550840499) (lf 12550840499)) (node (lf 53332689936415) (lf 1044942878038360132) (lf 53332689936415) (lf 53332689936415)) (lf 3260743)) (node (node (lf 83418980840616371656237060) (lf 1144052852273938460) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 13356277955) (lf 124808529952848) (lf 13356277955) (lf 13356277955)) (lf 1941675) (lf 3506559)) (node (node (lf 17044242358287) (lf 8412553062806469427246) (lf 17044242358287) (lf 17044242358287)) (node (lf 51132727140365) (lf 5682272792713718054926) (lf 51132727140365) (lf 51132727140365)) (lf 7852564533) (lf 98964972601396))) (node (node (node (lf 106501) (lf 86866519113756) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 9372081013107238862932) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 96767358779418) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217)) (node (node (lf 1171471) (lf 102261024309276) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 1022435872735952918) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827491) (lf 1153035866970128452) (lf 827491) (lf 827491)) (lf 3227993)) (node (node (lf 7895918115861830975622) (lf 9371783745845017919518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1630279) (lf 1022438075651555408) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 9060319260)) (node (node (lf 794649) (lf 1135006070466150452) (lf 794649) (lf 794649)) (node (lf 131405666967695) (lf 972874286065451022) (lf 131405666967695) (lf 131405666967695)) (lf 7986798647) (lf 139647037456438))) (node (node (node (lf 1630343) (lf 954857684640038940) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 1022398488668962828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691792317210438467608) (lf 936839988267057190) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211543)) (node (node (lf 1187857) (lf 113256140750876) (lf 1187857) (lf 1187857)) (node (lf 104466155454618) (lf 1022424878559035428) (lf 104466155454618) (lf 104466155454618)) (node (lf 9003074083391570215076) (lf 1153042465382170712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539303)) (node (node (lf 1269787) (lf 1035914783230836766) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 7674485122781442850828) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 86870344515614)) (node (node (lf 99517413499043) (lf 102261024456762) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912791167120) (lf 5682272796012252938260) (lf 114912791167120) (lf 114912791167120)) (lf 17248985273) (lf 9060483148))) (node (node (node (lf 1384593) (lf 1026916379263352860) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 1022398488803180558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332555767885) (lf 114361021218896) (lf 53332555767885) (lf 53332555767885)) (lf 3359023)) (node (node (lf 1812111379) (lf 1135024762163740700) (lf 1812111379) (lf 1812111379)) (node (lf 1024045) (lf 124807724531780) (lf 1024045) (lf 1024045)) (lf 62129454227529) (lf 3506547)) (node (node (lf 1946378253) (lf 927836086473424940) (lf 1946378253) (lf 1946378253)) (node (lf 14564270277) (lf 936845488912203788) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 963864887183458348)) (node (node (lf 127005338443943) (lf 963872582355566650) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995625029) (lf 990893083024130068) (lf 51132995625029) (lf 51132995625029)) (lf 2072701) (lf 117656804786262)))) (node (node (node (node (lf 1138823) (lf 1144040758115811430) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 125351037239372) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 101165136855062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204243271870)) (node (node (lf 7453250302387237781643) (lf 116553870131228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1022431474555158548) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418591) (lf 140751448506448) (lf 69825364418591) (lf 69825364418591)) (lf 3490125)) (node (node (lf 954846693886673028) (lf 6862999530218191224862) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 1022431477776384068) (lf 1613893) (lf 1613893)) (lf 1859787) (lf 94560953008133)) (node (node (lf 105014032031895) (lf 95665028595758) (lf 105014032031895) (lf 105014032031895)) (node (lf 100344827939109294114947084) (lf 855766402102116366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007253) (lf 1026919680147488820))) (node (node (node (lf 1155205) (lf 86867861291036) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1144031961552912470) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804250415303) (lf 1153035864151556122) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 81605370723237347941498886) (lf 1135009369000722460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1396180759362289702) (lf 1022408385213284378) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1859779) (lf 936857580453101638) (lf 1859779) (lf 1859779)) (lf 3375457)) (node (node (lf 1677910037) (lf 927828391100006430) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 140751447810128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980484269) (lf 8926265372)) (node (node (lf 11208532131) (lf 1026922976333217846) (lf 11208532131) (lf 11208532131)) (node (lf 1071971074416656526) (lf 101164599984142) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2023639) (lf 954865384510095418))) (node (node (node (lf 335897) (lf 1035922479140667420) (lf 335897) (lf 335897)) (node (lf 1360112928808026126) (lf 1022408384273760268) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14564368585) (lf 107764891648068) (lf 14564368585) (lf 14564368585)) (lf 3162395)) (node (node (lf 139277) (lf 1144027563506122780) (lf 139277) (lf 139277)) (node (lf 483381) (lf 1044959919126413348) (lf 483381) (lf 483381)) (lf 108203214782563847118798886) (lf 3457387)) (node (node (lf 10671579283) (lf 783720898263105580) (lf 10671579283) (lf 10671579283)) (node (lf 7047028807) (lf 828743704692031500) (lf 7047028807) (lf 7047028807)) (lf 17114718415) (lf 86870344859678)) (node (node (lf 125905692598437) (lf 1144016568389828666) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027391120) (lf 855768601528057876) (lf 14027391120) (lf 14027391120)) (lf 17248886969) (lf 963883578881130574))) (node (node (node (lf 1646761) (lf 1144009971319816220) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1022408384407977998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332555702301) (lf 118759067730008) (lf 53332555702301) (lf 53332555702301)) (lf 3424567)) (node (node (lf 12013707411) (lf 7516979228) (lf 12013707411) (lf 12013707411)) (node (lf 8388976669) (lf 127558583976040) (lf 8388976669) (lf 8388976669)) (lf 15638257833) (lf 3219847)) (node (node (lf 237581) (lf 927836087681400876) (lf 237581) (lf 237581)) (node (lf 15638143177) (lf 936849886958714892) (lf 15638143177) (lf 15638143177)) (lf 2023651) (lf 1035922481221517356)) (node (node (lf 1035920284480454790) (lf 1035930175722487866) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51133264076821) (lf 8117504222524730900500) (lf 51133264076821) (lf 51133264076821)) (lf 141304224653533) (lf 126452763508832)))) (node (node (node (node (lf 1204363) (lf 139647037456496) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 963883577471844430) (lf 11745468587) (lf 11745468587)) (node (lf 9003002017000365523092) (lf 891795195900248086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3416479)) (node (node (lf 81000833945388945089052676) (lf 126450682740764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 140752723279892) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510338141) (lf 17181376606) (lf 6510338141) (lf 6510338141)) (lf 3457359)) (node (node (lf 1237015) (lf 86867861487646) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1044959921273897028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 95666571690012)) (node (node (lf 104464276209814) (lf 9297996781644673400884) (lf 104464276209814) (lf 104464276209814)) (node (lf 44535523106831) (lf 1153003977508569102) (lf 44535523106831) (lf 44535523106831)) (lf 16980549813) (lf 8926101558))) (node (node (node (lf 1105927) (lf 1134993975837704220) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 138546787516512) (lf 97318390243469) (lf 97318390243469)) (node (lf 972895731106496662) (lf 140749300858916) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244303)) (node (node (lf 113811198713999) (lf 117653516156956) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 1022431474957811738) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280644) (lf 140750776680518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 5972893717) (lf 963857189192777758) (lf 5972893717) (lf 5972893717)) (node (lf 118211393151171) (lf 124809066037336) (lf 118211393151171) (lf 118211393151171)) (lf 8523751535) (lf 126452763508764)) (node (node (lf 12013887651) (lf 1035945568885194806) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412365) (lf 1153030365788028942) (lf 53331750412365) (lf 53331750412365)) (lf 17249001705) (lf 102263507779642))) (node (node (node (lf 1253511) (lf 810743593928343580) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 1022424876948422668) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832787611) (lf 990899681972944964) (lf 14832787611) (lf 14832787611)) (lf 3178785)) (node (node (lf 11879456911) (lf 1035944469373550620) (lf 11879456911) (lf 11879456911)) (node (lf 3959857197) (lf 124807321796646) (lf 3959857197) (lf 3959857197)) (lf 9076870068535266394310) (lf 3408241)) (node (node (lf 12550627475) (lf 94563100704812) (lf 12550627475) (lf 12550627475)) (node (lf 5973352521) (lf 666609716973174796) (lf 5973352521) (lf 5973352521)) (lf 1657386792662171752) (lf 1134993976442454046)) (node (node (lf 8412490009117514285188) (lf 9298086856935755857978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916739) (lf 828752501322055700) (lf 14295916739) (lf 14295916739)) (lf 1153056760913526968) (lf 113258758275150))) (node (node (node (lf 1812045835) (lf 927840484519739420) (lf 1812045835) (lf 1812045835)) (node (lf 97318457409704) (lf 1022431474152505358) (lf 97318457409704) (lf 97318457409704)) (node (lf 68725718556701) (lf 17181311070) (lf 68725718556701) (lf 68725718556701)) (lf 3522875)) (node (node (lf 14161207443) (lf 125351842578460) (lf 14161207443) (lf 14161207443)) (node (lf 140200551768223) (lf 15235268792) (lf 140200551768223) (lf 140200551768223)) (lf 892971) (lf 3441021)) (node (node (lf 51129237020685) (lf 94565516967980) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695947) (lf 1153035863212032012) (lf 1695947) (lf 1695947)) (lf 1859763) (lf 810743599364210734)) (node (node (lf 7046766631) (lf 8486529196882861523002) (lf 7046766631) (lf 7046766631)) (node (lf 102762974726246480931749908) (lf 1153042460818767892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104597410012) (lf 138547391594592)))) (node (node (node (node (lf 1597587) (lf 783713199668314140) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1144027563506401358) (lf 11745452195) (lf 11745452195)) (node (lf 52232775720983) (lf 972859989193064470) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 102259682131996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 124807321665558) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321753) (lf 118760007254104) (lf 6510321753) (lf 6510321753)) (lf 3490133)) (node (node (lf 84023517438318590189256710) (lf 837756398552432670) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1026930679425286276) (lf 124807858077766) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194605) (lf 9060139036)) (node (node (lf 253981) (lf 927840486801653812) (lf 253981) (lf 253981)) (node (lf 100949364644900102929465414) (lf 693632414249074702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523800679) (lf 8926265398))) (node (node (node (lf 581639) (lf 94561624227868) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1135033558256975974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 104465417158694) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 6420178585566483398790) (lf 7516815388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11585104749883086422042) (lf 140752723329050) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 130307766132901) (lf 990906273539784784) (lf 130307766132901) (lf 130307766132901)) (lf 3506533)) (node (node (lf 14563877015) (lf 1144001175227203614) (lf 14563877015) (lf 14563877015)) (node (lf 8486430125394151096454) (lf 140752723869788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927759) (lf 138547391594524)) (node (node (lf 55528894308389) (lf 1144040757645852726) (lf 55528894308389) (lf 55528894308389)) (node (lf 62127843418129) (lf 972855591146553358) (lf 62127843418129) (lf 62127843418129)) (lf 16577798329) (lf 1144016568994218042))) (node (node (node (lf 1253509) (lf 927837185984806940) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 1022438071088152588) (lf 105015240155279) (lf 105015240155279)) (node (lf 14765605018) (lf 972886382975057990) (lf 14765605018) (lf 14765605018)) (lf 3178789)) (node (node (lf 14027202705) (lf 117654187327516) (lf 14027202705) (lf 14027202705)) (node (lf 434221) (lf 1022435873809694758) (lf 434221) (lf 434221)) (lf 1908841) (lf 3506545)) (node (node (lf 1946378253) (lf 837764095133827116) (lf 1946378253) (lf 1946378253)) (node (lf 14027399367) (lf 855768600991186956) (lf 14027399367) (lf 14027399367)) (lf 958547) (lf 94566925910060)) (node (node (lf 1368103) (lf 8486457139288823463994) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 140749300727828) (lf 14430134419) (lf 14430134419)) (lf 1153055660596461752) (lf 1135023663256404052))) (node (node (node (lf 10403029131) (lf 1026919677798285340) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1022401787740766228) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 17181425848) (lf 53332690001999) (lf 53332690001999)) (lf 3227973)) (node (node (lf 1220629) (lf 1135033558256893980) (lf 1220629) (lf 1220629)) (node (lf 1144019321196232862) (lf 124809335210076) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 109412288176133264657432618) (lf 3383707)) (node (node (lf 6375596059) (lf 1144008871808729132) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 140746884366348) (lf 44535388921869) (lf 44535388921869)) (lf 8389566565) (lf 95666572230702)) (node (node (lf 12416524455) (lf 9371981919621785370682) (lf 12416524455) (lf 12416524455)) (node (lf 121510330785941) (lf 8117261029244364079126) (lf 121510330785941) (lf 121510330785941)) (lf 1720444884832141406) (lf 1035953267547095140))))))
set_option maxRecDepth 524288 in
private def p23784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c19f433d808e0cf21a1c0470685075e01981d6814700bc05140a1805e02820dcc4b103710c36257830c822700c4089410f8062043a086c0310219030e02080c2818b010406244dd895a1372093c043024d04a60218128825b010c096412b808604aa05fc041017d030602080c0814b00bc052411180620442092c043024904560188114898712ac26144c58956131226dc4ad09b5136625684d889af12b426b41d5806607520eec03303b9076601981d883b700cc0ed431f806a0c7a18ec03506390c8e01a8322864300d41904325806a0c92263c4ab098d379e0198de699bf011466f4d2b806a34aa6fec501011316ac3034087817e021c04485149bf70d04257830b0af537e62888227044a15ec6fbc3dd07be008a6fac5110a1e023c6b34df38ad215bc2ea4a2d86e60edc1d04a19945a12142408a18945b28742458a2c9be330a40af8b6c9bdf16bc21c856b0bb137262d7858f089617622efc01b06f237222eec5dd0ace177a6f6c15d02d22d826f5c5d50bae051415d4de98b1e0f542bd4de780b2004c0ec4de59bca067c0d188f09bcb24f40d288368de712a42a085a71bc91ac635886f29bcb07942674de38f5211cc3d74de18cd209426efc5ab1ae9199636e86649bbb0cac58f4ddb806200cc2c88cf88d2f1b7434b442b885615ea6ecc2910af5375e14082ae8ccf1bfc3334ae183ea2b826eac46719ed374e0188035082a105c21f846509491b0e23e8cf28d2b1b0c37586949ba3112c21a46bd8dba1af26e7c53d0999188e374862300a536e60298db903851bde35d86eb0ded373612d81ec8ddb1a8c322c6ed0c891b8637a86e10ac936fe0d58dbf0c9118f6377863c9b97039408f4d3b827e0492315cd3b0c5537261a083b29b8f0ac4381866f8dd619ba371c6eb0dc61592353c6e90d4d371632b86338dda18ca6e1c1ab1b831a9c6dfc6e90cb536f6377862a9b7705142eb4db98cc218826dbc4490c4b014c31286a88cc71ba43314db5900e20240384db381b201c220cc14500e11046208856b083136c62a783770c1e15c422d4da988be11742858da89b5f35c4230851507c60f8410e8219004535d62a88d749b5b179435a4d4988f63522350c6eb0d411a6635b86988cf7037c03846778cf619da362c6dd0d8936ae2318da98ae2183a6d3c0df079e01bc13e4da59ace14526d1c51f0ab11ac637a86b08d231bfc3484d51895235426b8c50f0aea118267fc32b099933662708556812711bc294809319fd335666a82cb19b20a346b8464f8dda193a6d0c62500a533562898225044e3352367c5370bf513fe36784fe9b3f046c6114d9d8b66181a6cdc5e10b4217fa6ccc2cd1b2f15e46cac28d051e35be6b784629b270f5422d46178c2e1bca6c8c3b90ab1363e11085149b1b02f41d74d819b021a826c5c22105e615441628d898ae6183a67ec15906fa33f46c346018bc618026c3c22702b20b2a6c2c5430c01340668086908d6b168c2ff46198c321ad21ecc5510c1d0f5e1eb83d9004509e617a860e84ef09e403382768877029c1d74437887615c421b4d838a8a17f62f185a30bf9360637587029aff0de41ba80229afb178c2f48d7b8cda35e62f1859f0a7a17f2268c4a909a135de256854b067616d426e4d7585e618226b9c20103f6130a66fc4ad096207b2365ccdf0bf5187630e86cb09fd35c61478d6f86fa0dec0114d6d8a5e09026b5c25b04f535a66aa87029acf12bc25880229acb168424585fa9ac71be4346c6dd0d1935862ab8d5f8de61bd436b4d5d99ba1b526adc51f1aa6155c33386ff0da9356629b8d578bc617f26a2c4ab0b2614ac2614d29895614b469446fd82aa338a336cd450df9186e30d866c8cd319a46aac6eb0d85354e10882508d9b1b3427f4d51865613426a7c0db04f5353627b85589a97085414282be99a30f5466845fb8bc617ea6a4c5950be1351e10a82509a8b1bfc378466b8dba19aa6a1c66b0dba1c126a0c1eb0a9a07ba312c6d30c4934fe183833e855b00cc0fd81af03b10a8e151856d055934f631e8d3b8dde196269cc3db08b903c607880ef0af534de14382c49a6b00c42c78591022934ce2b98579086934c6018814100e134be0d781d69a5b16441534d2b895612bc18f4d2984361452693c04503fe01c2692c0ed0219348e076814102193486034806700aa07bc01083409a3f12b42d8857a9a3b0aec68dc59105553466076829d0219027e017809e8cc31bbc3304d1783f601140d781ee9a2b086c1238241059601fc06d80a09a2714ac2c985f29a230db40384d0f80ca114a368c68f09fe18643684d0d87a211042124d0b8aa60eca684c14f02a6008a683c3db19ca118c682c37b067d33b62f182850b460afc67685fc9a0733d42524d018dfe1aba1e5ccbf078b0f1403483ca99ff0edc1b9838e99fb15e42314cfb844a089c669ccd308c533ae19b80228a4b129c2c3852519d533e614382aa832f065c12f819499ef110425244c18956130267accdd0d5d33ce1ed8cf186ee116a677c37708c533b638086738dea19ca675c1c1097933a61db84a499cf0554672c37719c70f6c2314ce18bc6151410885fd19bf13fc38086cd8dea1b3266ec6ff0df9336e2ca85f699b311842bc82ca99af0f6c22d4cd588c2334e1f083e30045334623d845a999f11fc1b9832b073d3336032806b04f9) (q (ReplayFast.packedGroup 6 0x341c77e8c6b1dff03741e64efd81b609ec10582090bad3b2e06d827b00de0f3a5bcc1a916f23bfa747c06b1d1d2de678181a3034a127424d8b789783381c13d4b7996f23b2c5de8efd17812de65bb8b791dfb037c1b58efc9e07035c780827b0412082c035806f0132127424d8d071de232f4229858f0b56175a780c55104be183277fcb6d0346069424e849b18d631c41b58ecb1756036477ecd0707993bee2b385710825380e1ed8434862f138418b40999bda0f147018ded1c76026277cc0f31a753bde2028ef59d3e043c2c880f09ac3146c6b040998132325e63b849d18d502660d481a5034e068c13b8229013209ec1048c97093a323a779c34f0c450266034806501b6035c7798cc316fe2f141dd83bd00ea02640564ef38836127424b849b16ee2ef46608cbd00ea025431686290c9218cc056839d19620cfc218801f183a1b947628bf29de3037c1e68eef80de09ea776c5050a260902775c52f0b2e17da203c3fb080e15ea774c40507fa116a773c0f90af53b9607281029dc706cc0ec4ee18536043276fc1fb03d53b76204810e9db7040400080949db310c40944ed78b1a130a76ac06709e93b4e20d84529da303b40874ecf874a03641e440999d920262356c6390d593b3603f80a09d9701d405680971d9336f431a4ec782023a6c08f40af80ea02ba762c405021d3b0e074814b023e19243294ec180ee02540a5864f0c513afe03e80d501813af606e80a09d7737dc7558435024633aa75cc20303b135866b085e89d3335fc74c4eb7840a075a75ac2fb017a0bf22cec59d07ae105208ec0e902393ace03d80ac9d630d5c5964eaf963a2b7c2658b389d5b0f6c21c4eab9bee10e2754c59f1af235a436e4ccf86ba333a0e1c1ad03853a9e11b81d69d4b0b3c16f82e110813a8e12f80d704e93a861438e478596391c1634e9f82860452164c21b05913a761cb84289d3718f43234e998a96145274bc0d501493a560fc8da09d27148c25e4e918c5e1902747c06504f51aa66d086a89d13046c2d48e888d531aa42224e8d83be0952745c0f3024d3a2614082b0939727541db89ca9d0f0b4c4814e858a5e17ca741c59d0af53a06032810e9cff152c2da833b09ad39f62a286009cf7165c2f9426d842e09b273cc2170a2939de2a882f30c1d12f618984bc9bf30a1c6fc8d369ceb068c0cf88ee9ce716d42bd4e718b361302718c58d1c6139be2d5860a9cdb04ec0924e6b850e0b2a734c1d30985399e0f282509ccb0a1c1634cff8a8e33fa731c2270591398626f84d89cbf144c1224da5827e04aa161c15902ae0b0c6d24e5d80d20c7a72dc58f082539661e984129caf01941e74e55850e0a9a729c5b30c1d39462488d84983f307c0c08bbe9c9f074c726c52d098d392e10d82c49c930a1c2bd4e4784420c02722c7010c2e17a2721c5210afe17a2720c21b1a6d38fe0e382409c6316b47184d4999a214146a44e3d86120c7271dc5b10a92181a6c0cd81084d38e626f832709ad38c62758d7389ae136c280854d1ae638c40f54e3787aa103a71ac54d09ad38ce0d981d49c6306bc2614e2f860e0cf26e7c46d1c020edc6e786fa8d3b148c220858507a2119c18983f507161a3434e4e2d8a9216c41b0836f09ad38ae1e9840e8163088c058826c840308040f54e2982820aea713c0f11c4b0a640864e23862a19e40294e2186c20d8c2ea4e1f844209c2704c52b1c11387604280be9c3703cc70cc13d0249385e10684f49c2b082415d4e1384da09bc10f81ee9c2305040864e0f84420b12706c2910032056a062c085018934662918d189c1716642604e098b261302703c551011138161bb8cd09c0715446ce4e0188da37fe29385e88dd30edc3744ded8a9e36726e7c619094933de2348cf69b9b080c0ee4dcb8b16175a6a6c20b09e9346618984b69a0f16ac37f4cff842213fa1d5c50b0755333e18383408dff153c30346f58a8e3532043c041010d177e00785de8ddf169467f46eb808e341a374c53f199d1b9e0b68dec8dcb00ec6e546dd8952373a36dc0451b991b4e09e82ba8d8314ec6a946b58bc61ad235dc1411a3112de25384b6820300a408044cd895213320e2c02b0389070e01581c2862f00b418b4315805a0c5218cc02d063102660138098812b009c04a4097804e025a04dc0270135047e01d811e823b00ec08e410580520412055c039015502be01c80ae815b00e405641078052041a081c02902050cbe01f832e866300fc198432d807e0cb2199c03f066517fe2f185fe899f12a4267468b8dea1a2a35cc6f50d711ade37f86c0800b1b4c002462f8da618ba31cc6d30c711a1e36986868cff1ba433f46498dd2192231fc6e90c7d1a1637486848d3f1adc34f468f8d6e1a3a32ac6b70ca913fe36e84fe8d571b7436d469b8dd61a6a340c6eb0d7519e633c86808d1319e4355467d8cf21a22328c6ef0cf9189e37786508acb1b9c2b246218dca1592029c62700a5187e31080528c2b187c02940058c2a00126c2c5e31b090afe2f282be8bd317842f444b9894e12e225dc4a7097512f625384bc9a0b011c6824d3b808634ea6a0c0451a8135ce2558d729a7f011c69f4d6d843635b26b2c5431ac934be0fd8d2e9a4700c46914d25806234920f5c04503d507b602281ec83df01140f741f1808a07c21a0c04706810d160238344867f) (ReplayFast.packedGroup 6 0x29fa083c1070c3d3eae06780d314b53b6e31e8eda820f18f40834fa9881a0c8a7d3c029005a2a2a7d2c25f04f53e660b58f989f47003c02a80a09f430a747c64f9f965a128c59c4243808e144425684af06be0d047b68247048a00cc10280df04863e240384f9d807a00e45374f9b80fa030a7ccc16f148d2b4e57781f715a52cde59b8b2509362ca259bc4a3093a2cda7cbca9109462a3a7cac64b023d3e4e0ae8ab29f2303b40894f8f82be3e3a7a4c13b1e913e3e067807702f60254315c62b03553e3625584b11ecd3e2e098811e9f1304f47c3c56f0aea10e27c2c1a31f07069441a4b27964e128c2508b34964f2c9c24f8b249f0312ac258820703b13dfe1de8313161d3df658c83f116751c6638c871b00e13dee59d84a316613de61b2831e9ebf00c47af4f77828204527bac4ab095a236446b84e111a920ce25584ad106613844184f7386ca3db27b8cf5b0bb53dbe56284b515f1297e7b78a5f02d2057c5498e8315753dbe0b8816302da292c7418a468fe323b427088ee8fdb12ac25687f10fda13843fa4f6d81ba0f3a121c14500e2082410282429c4315bc2b48e209ed7122c4974f6582a63d927b4c491142937762b785090a1e15d425680430082011c3f8843d07661f8c6ee87d29ecf08140ec4f65829e359a7b1c1f70c992aae58f8b3708422aaa7b0c50f0aea118a7afc0ed1ebb01fc6b34f5b895612b4036806b09e93d66287857508b53d5e2028e9e9bbb122c6ee4f5580fa02827a9c0df07993d462c985f6994f166c6534f4f8c4a110a7a6c1b505213d2e29684c09db304fc76c4f4981d604327a3c377075d3d1632c863d02013d0e0ff81ee89ab03ac09d812889a7134c26a85d49e83036c04f4f3f83b20ab410384d89e7b0a3411282c48403137410084d69d07050c6924cfb8b76171c2bd419d808601040ce4c9982aa365c64c4ce790d20b2a64cc155059a21a62898cfa8e2b1c5443548638b163a1242fc3d31d05207e2c585f28ddf12a4377471599ce21bc38a82f5103e068c43247158e2a0f6c43183e10ae215e4673886f0c1e0264286854f10d20d14166885f0656055440f848d19313cee2a782789e731aac78b4d95887e10d238ac8650e2a218c673886f0b563ce442f83bb08fe36541e28cc30c0a32726cac86519ce36544374f398b56153c6ca4f37864e0ed41d44d9584f2365279ac13d02553cbe35b86f08e2b1c5479784631e67144c1654f318df21aac2aa4f2f90ca05546cac1a3103d1c56673886f0e2a1c5c797885f1b2a0554160881f10ca121c1dd83c519393cbe2d9854f19ca0b043074ce799ce2192796c1c71e013cae19d85b508693ca629682449e4f0dcc1cf4f098dfa055428982cc99cf3c2429b8ce70bf61c14355885d90ba3c961de8f238a3a1562673c48119ce218a790c47b19b5339e242848910be339c40f4f1f82aa33ba78ec591050e0a9278dc4e10a6a3c5e28f85568987130c4324eab86d20c7a42bc32b1aca122c3828697073d130e261886f1e2e21b42c0857f0b06218442b8867095616ac6f482871d553c66187838a9e2f130c43786111e2b01e44354f118c22341a261c85d0986219c43583bd1e2214dc2918ebb8e0a260635585588987130c42b858910c22604436852b0afa11ec2fb483b87aa1172261c98110da14ac42e857d1e221c1475d86ab1076074c26184df10d63c4e29b851d077a1552788c55b1e213aee38286ab10ba14a44358537077a15624c0cebb0e02185c4c0886a9d7715fc43384ab0b06215c2c088610ab63aec367886a9d771c5438b848109121214431881f10be16bc2258ce502a637a41448eba9e2335644354f0d89be155a785c4df1aae3c343824f01850e33e41528141021d260e35c86d693032604700858305d23aac7808856930326044c182dd10b9260628d8f0b1e2217a42c189809e233c2c23882e310ad3c3e27084b69e1b1aac2ab4f0b85d23c02784c5a310b13c1e2b885da9e030a1c2fc82e71076086c69b82cb02aa0c0277ecd5d0bf53b2e1bb8d929d570b5442d4e69828e0afa656c3db0af5329e2968e68991f11a42c085e897e70f141e780d90765048600e801702423aaa5e0c12916f303dc07a857a8cf301f406a80a0820b0fc407281048c9b033c013803b01ca187c31e83b08b0f0db41e743b182d2040a1d5c0e702ba040a18cc67d0c9906fe1d583b081331524307407980f2026463b41a98946332204cc09900de01a45e0409980f2026471d85ab1a0e381c1a18cb7078a06a40d28cc3077a128c1e084a11992332c63b82771d1e08a422983e50b1e100477e8cad16fe0c1404d83150cf218c203cc079077606fc7038f06837f01e41c880991c760d0c0df83cd01be0364630839d175506fe03c83bb18d632c41ce8bbd01ae3c0413d8209191d01e604c8e3b16f20ef428e8e071e0e3c246358b2f1666069c0d281a90936125c13b8cbd1d9633041148b77004e3a3c22983e5080a10042d58d0717e6329c3038343070214cc6588559007e0c141a486d90dae1a043668079012a18b4342863f0cfe188c1978107063213942c381bf09713c2668383c49e0f01a4037827b18d6126c1b58c709e07037c1e74b7981322de424e849b1c0e3b2e7658f0300d201bc1b5827b18d53c0e781806b00ca09ec782c3cf18d53b2e6388ecb19793c0e229858f0b56))) (q (ReplayFast.packedGroup 6 0x40f62a4903ca01f14dc2fe442d827e10b2738c34d1ce13f66066900e9fa703347e94fd5819a3f52505c35d1fb111c62388a0a9f8f07d47e34f8f82623e3a1d8c135076104160998104a077122435a423781b608da2cec13f2075042e085859c9fbf08147ef4fef82763fba341c1430d0540fe2d98e76838707d40e14ac58a062b127dec15f1f791bbe29f86ee815f03240574ea784063a9a372c12f0dc91b762cf86dc8db707f436d4d4b8bca352a35dc0310d75216e38a885a9f3703547cd40998b620262727c59b1c9d38be1ae8e2e9a7f0d7469f4d2f806634ba81ec5b104012ebe0c08183175d391672285fca04f0a2c81344198412106211bc203046e09f281dc433025110b621681288543050408a82a1053d40e606e80a4a06f166426250358aa63872738c41d072a0cb20eac1d51ce2075a819c1f7096a06b40e250318a0a0eba817c0dd1d992a260be8a88a05b14042868240a05716bc21e4a9f84162a7a045c08d01161452814c4012009409e14480229dbf06bc76f46098aa20bdc304502585120a2c6bf502386e60e2a810c4af095a15d42b7843504df0d7c19f426784de1434133501f8b1617d27a8c52b1ea1407625784ab06413c3e28c8f0ea03701fc04f50199416234c23988b8941711e423b8a0a996708546764a19943228ea5dfcbbf19760e5c65950178d5e33746b250158296193c31d4ff186a20c141ca8ff09dcb04bc7724ee7867a3f5c1a040fb81f63b9a809c0750192025a11ac2350a2918ae3158096a0230d84038500f80f63f4a806c15f00ee009c069813102f600ec30a864f029511162e085cb01e1040e2228102a01716b426b500984ca3872344cda10cba06aa124c369063908fe11f85070491167600b8011001200742ce45bf8b7e15ea321c31906611116321868908893d167a281aaa00f07547a581d8a00b0c1c1ae831ca0070d9c229500181a20e1404b4fff80ee025a7fec5b31eb936fe098817b1b7e047a7fdc1ff05753fe603a8ff7819202b27fac36106793fce07981289fe3108c1964fef81d6064c0934fed81d63b62306c54f0c193fae0768ec09de700fc7794fe9801200440384fe783660a4269acd35021d0a7e078810e852f0a7c14b857a9db736f476d4fe58712025a69acd3501e13f8e200831c9fc316bc2d683409c4700fc1828e229fbf0a5c0ec4fdd82220a64150857a9fb7060c7c54fd9860e333c19e8fd78a9613621d5c1350755020604080830a293f561cc818501593f4e1cb80ac9f8700a47e14edd915221fc16c88f89d17064470e468381da3b721d3c13f1d150e8e1d183a70a2919461b583ce862b0d24182832d062a19443414f5d8a9e183a131c3090645096612c82630a293b1603480a09b83008419c81ec888706ac6e084429d83050c7624d0f80d2343a69ec3d30896163c20a4d119d36040a558c1ab1a7a040a54fc0df1a212a2603d80aa8c8305ac0b08b4a848714bc11485690aee14442f986110486005c0718a890c8203b407582cb1f2e0a747ae8fa714a62ac40678ec102f205ec17e8a9e9f4f05bc0b08a4a9ebb19042978243002e2a242888f97053a3d727cbc241048e3aa606d80a08c8314bc1218017151215a42f985770c8217441534a898a2212ac2588ac50142019c06d81d904811906121850f0aea190407984628c833f1412180e3002214bc2ba85110aee12ac25684b1095e03f45448ecd00d2019c06380db01aa037418f84f504823edc7d38ae11f1a0a4c0f78ad31f3a368454286411f2e0402544c2430aee14bc2b485f30c2217dc28884ab095a12c42578247048a2b1410182a703de173c75485750aee03f40ab814f15113f362108aac9f2f05ac5424f7f94b6128c52e4b099612128c5834f5d846e2b92121c52f0ad217dc25584af04863aa623d83228c5f237c47688c706563aa2121c52f0ad217cc2888fbf0bee143c2ba847b04863f5c56242438ad215bc7bf8fd91faa14447df8577095612b414982a71fa618bc2e880470486359c0398f971eba2cdc7cc8fd09f2f3f1425584ad1f5a3f447e68f9701ce040431d864f0346052a7ecc5111f7e143c2ba82471faf3d742314f7f8a223efc2bb84ab095a15a42e78f5b021e0a9c7c08ac504822a1c7ae8d4d1f5a0db443a888310fa21e47bf887e90673e140d188329fab044c087829d0286176a7e9c50f0aea18bc23185111f7e14242878577095612b42b48f5d048a3e645628fd1054e174459b8f03078a016c1d98b41810a359a317c5111f7e15dc2b48b17152a05ac3178abd16823d7456282a70ba22ce41f8849b11a518be0b581350452039c08086410c5e3ef4577823714c53f463f888ea9f9b2ae42518ab69ec7058455e4ea991e623ac47687f11d513d767d18f5c958b14447e64a8985fa3f145448b0b14aa2c145848ad7153e0d541f88f62950f2b1414a8a869f9f032c53b4fcd848e3ae41224fcb880a3ed27e4c38501a2026a7d7c36b1e052b867d78b1706a22cb2560cac115c22b3a7e3c29503853f1609c813515213f0e6d0864102053f060b78a529f7f00cc01782469f6f14442bb84ab096215a412282411ebe3eda7dec0cf1f7701dc04a4eb9895612c475c4fb986ce0c7a7dbc2a703b13ed609d80eb021d3ece17b860e9f6303647aa4ac183f207dc5604faf86b20d545874db9835a36e27d6c16b02c2) (q (ReplayFast.packedGroup 6 0x453e1b583c689af16c426b4c259dbe30928a6ccd719e634128a5c52b2179452683080a306fa338a8a3c0bd1a151b461b986d0a28b14e41dd8554a28714d42aa418780f6061a699c5b30af610f4699813f16f204928a0c30f09be3822763c0e51d8d364628e8d90a27f0b4c16a890697d716d45f54cd199a2141466d4219843207aa89ec2d3059e221289dc307063d3b0e2cc8f4a830f061c7615139a11e33bc1ea847ca26f0eec2ac51358a6e1552793c3b71e4d429601e803b05690e362aa90a5071944ce7868ca688c3090412281c7004643ec03f84608beb0c7c20b45978b2e17d2898c14719dd44be233846b117d26661de8998a25b0de41d7512b861e105a894c52f1cf5449e21c91258b6a34fa891cd3f0829448623d883a99d312146744beb867610f21f4c485077612921f3c3e907ce2faa118c231047214521fac4a706260fd2659c54519653ca610d8f28a23f15c4303511d8aa639e2739c4ad1ce5446e1879022825b03d4096511988e644322f4c51b0bd10dfe14382ab01da3c02117c51d06fe08ba88bc3370619445629b8543143535ce26090051ae539ce1ed8e729c730dcc2aa8e39073d444e1ed8f2b19c944465bc812ca21f11f469c447788ee443629b8e44a21734dc2838e7a9e5716d419d8f2b1df210f2784c1551b2e3c22884c5430bf537e62cb8df8a20f147c28e89689ca7394c2858cd6a0a314341224a1da09e414422d461d89521872268c53d09a1284e5098a1d077228da87cd0f9133544162398dfea20706cc2bd5101a1ae43fe45390fd85aa23c287dc51306f60df47df8022a1f326941dc899ca1ef16cc2bd50f5917243ce18988eaa1e300d40188bae9ccf08447334f3382aa3ccc37e50ef90fa43b616f884aa1d70f6c21c818f216742cc67150e9a0723d1a873c03300620aaa82dc13b20b5439619d85b50a9608024bcd0e512f20ba442550d785d20b4c4f949a7a1ae269c17088f0a1cb0b9c17288f0a1c7055483150e183ca13427b5c5451aad3da67b4848f1ed53da67b48934a1bf0ba44534d8f8aa2363a86ec08b2115436e2d9860a9ddf01a477750d997ee05a45be50d785d24356171887c859b0bd40aa82cca1a716cc13c50d1862627b2867c4a118c5433617b8f5ca1970bd472050c985a6431e168884a9c1f0bcc70744d78a92135a73cc52f048639e2368c6d1204543162d98fb2a1871aac35950c18b2614ac26350bf8a76156285ec0350066131a85dc5b308693ece2a88fb29e8b05747a250b98cf23d1a85bc3db0a0a118a85ac2e305d2221a859cd6f2163143c2bd50af85d224126b7c2891add42b6813857aa15716bc7564e9d823616a474e818a9e0f15ac78350a98626408a853c553075d12fe25f8530a14b137c18784c0a1470c0472050a1850e418a4bdc97b09c225f284fc56d0ae6176a84ec47308ee230a84dc045008e13722cdc59b1c911b060f286c083db06bc0f650998b66380a84bc5511ca537166e281aa8c5701dc067815f0c55425607381009e8b039c09a8f449d1b15242d88e8d09b1424e17488aaa12303c4089508f86ee117a6ecc01f00423762846c3b92045422e07d815aa1130ddc6c6469f8b0a14744c18d188acb0df41bd90270046071c15243f587ea1a7c2b2461d8a7e1872267c539099d19a62a983770a29133e1dc85548493074c124801b1f2d09461288669099d421e08b843c9cc319ac35582510aae077c730504b8512412a842c5490b6213625f3c3b51e8d2f961b3831c975f2f945d78be6a09708648255083875e42062828513048d41fe019802f047d0dfe1bf855899070b4c1688852981f006c00f815a974706145d142499c9e0924653490d924a0b444864be597ce0fbc1f98c82975f2f841f68be4971b2ebc6078185171941f60a08ed09cd7086c7354d918a723642434c86920f936ae22e845f0af23cca166c2cd0a1a144c6d5507d9b2e0b2a4d5c90705c226aa83dc08101412d3e0b5816f169d41ce7cb807f048d2fa61f98be89307260c2ab4bdd81b602924aad07305ca0b844aa4bcd97ba05b45e650798a76155a83bc4eb20eb16b426c505d85e24172839c88705be2152612d00509892f360b18bcc97bb2f740ae8c248223050c08850718ae615e4307850b08c541be06e901aa093080c83246b78d6e1b52648d04908b52f9e6488be707e23212836c0430082066a835c0df04f941a669990679a7610f2832c0d704f936664348d989b37123c6cd4d8d8aa63632831c22105e20b32830c07f01453c5e78b861d0da9211e16882d3108d3ade143906101da33e475b82a6a0c30a1c78081d700d6081408782a6a0bf085414281e50ce30abc128866b0ce138fe10c8e3ea0bb088469b4de18a823782673c15519cd416e0758126a0b33cd4095813b054d415e290857f097135be2bc828b1add0b0e1bb82c2a0ab0a1c6c3815707b6359c72450418a764102829c45d08be0f8c828c37d0045413e1f0837b08b54136011804720790c2e010830b2079412e0e381b8a09315d428a5047843609026f0c1e51bc2410a822c01904323e5a821c4e10de53a662568e989c8b146c7224ab1826a2ac2081c1370205388e1a48e229fbb05047ee4fb78a063eda6fdc0471bf5410628d85569b7f03a46df500d81d24032090c05f02411936098864c9cdb03ac73648578a86215a6adc53b1ab5) (ReplayFast.packedGroup 6 0x14cc2fd8e910f711f561b988568eab15242d8909a8ea70d841b583a88b37413c684905289f7168c6eb421f89f6087c2cd87530eaa1f540aa89368fab26cc240898a8eab1d4c51789e71406252a3a9c753102e205452189430b1616bc4a58815102e0f6c51c8487143e33940ab81591ace33ac2bd475387b61f541bb8ce50dfa055c0ac87f5091225242d783770dfa33940ab875302b21d546b383db0b1624c23fac7f30fea28dc6b3858b0b5e24c64a3857a8fab24c40aa87d5090a26ca3eac1550fa924c66bd893b090a24c26bdc4890922286a50bc52d039241124a1c15510d1166e10f84fb1286166c50b4beb8086011c21e494797d6011c675459b87b642bc739893b090a24c4672859b1e56251a2cdd0af1ce624ec2428931106a33cc23283db0b5e35ec2cd4ceb851a33ac5f54e73a15e12242488a1b19ca23bc3fa81590fe6055c6b38e7305da2692739c3db0b2216bc72449379ce624dc2448a2a9ce71204247893a942f250c27d8a17215e123c7c14beb8ae641a2501c4831471250e10f84fb1286279e40b8155102a21a239dc2e90e75250e10f8155128626ce3f98e7292870554240848512861f563eb87d510d1262e3f287e710d1258e1ea8cee92870554677857919ca1f943f38ce6843f087c4a1460b838e460a10fc4fb140627c42408489090a248c30589e707b627541bb8ce517d6024c3db87b91eca162c2d7857b04fe087c4c582b51365087e6729167017a154c10f81b504e10ad62cf81e51b061c1438186c50cde0ad4268460b89f6280c4f8848513aa0ddc45682e512c6447417d44fb8c1613ec17a89f1034a22b24cfd0770a5a13ac76f8ed689f713ec4cf4e75889611f24cfc923034627c24a1ca0112270ba445644fb89f63e14788899f146d13ee30589431cea244c243848d0fe628ac27d8e738fea21a227dc15902ae0b042d984fb1ce6162c51b4e73808e0f6c2bd8e73095e359c031833e9ceb39d47c14f2d9ace16442bd83e107aa3cb40114f8385d220d273ac943090e267a50bc2e911c9267e17488ee9287232c3ea87d71262286c2418a170b66267c2c890552165182e3058942933f0b844cf4943922639d48388ffd090e068446549139f0639d22cdce4305da250c2cd89129ceb39d449d5071a0e2444c8cd848d1455466e838893b2227121c23f8936a0e341c480889310906285a838ca1b2023153c8b2460b859a16ac456860b0c220ba450042cd82aa41c416646c7808e404230dc54703ca3544363861b1a8d426629785f69df30e4423f83b7078a32ea27dc5b307b6426421e818f1df109561ed837717d6444a127c25509f6093a8ccc17d1761465e2a783b2a32b0d7c1a051938b42123c2fd4d518b4a3542856c5910a1e0df485650b1a162118a859c59107b616cc859519186f202e41d94f178a3e3c5a2c3c0dd0b0d1bde68c86f71d25463e10381d6a31b0c6c20b4d518a7e35428c5c37b0619462603f8022a30f44fc45882e9140946162c8803300620aa28c1c591054a0a841554c9b893a326a612c5b10a92135c61284d8a3031aac83c4db9807a36e2734c2151cd10d8e1b1833ea2ff316c25a8c36a2fb06944804beb8a960cec5f5818d076545ee2328e42a2f311ac23388c0a2ef0cdc1d44f399e721c128bac0db1d9945ce3828e7ca10f144c7cb50678ad6159c8338434856b0ad419390869ac7146423983131ac6346267bc5370c011ac61dd8c8f0d6233da4b0c9611bfd358e6b1908ca2e311f4678516f89c2450a8b5c3bb217d45a60aa8e6aa127146c64749ef866e10f2490c6c5099922ae2c785d88d3b0edc1b9869c812727bc04988ab12413a461de8d029847153c1d449ff875227ee1b083409157068445549e5810a056a4efc5af0bb5274e187840e93933a4477249619abe42fa357cbc50302308a049c09313dd0f2e1bb914681270f2c4e98961012627944fd89c90d5e33744d889fe939327244fd83bd0796274c4b0809313ca38144ef844108ce129424089ff9e2227fa6eac3b708fe37521e5c9c9076e024c4f2847f072225841e5846508f6277c22084a50d5e33746b289ff0c220f1466143cb93920edc04989e508fe0e44455846f079526c624085a10d9d024e4d89169139227bc04989ff0b46355c38286ab1e4a27ea4fec36517e5265610f86688dc30a042c486e09313137c2164961a12627f2049c99513f645ac4f789c913fa16cc7ae89d30a3a0eec86289891156024c36b90be812711b434586172046024c1768e43061e25828b5c5b30c22182a4cad169132a063c4e489fb22d627f44f7916d8c2201e28b5c51d0b6627bc1de85590dae185c64789df13ef0f4c2258438932b27bc4e489fb00f245a428e83bd0ab21b5c345861719c634e41b8846507160c3c4ca861113f926561738e4305c625864b089f71c9e26528b4c9fb0a6e14ec4ff90c51311459e05e83771a120cdc68551658b56183a6dcc1f51b7102ae03a80aaa2c7115c2bd5161825604942d78b788be3162c2f8515f885e06fa8aec0db04f9089e0519061044e0b2a8adc01700ca04328acd0570dee390a8abc6b30949455623d8eeaa2a70b4c8a8c2d110a944160728fc2897b161425e4c8385aa320a090c0570241166e255859a9d27161474944d18b3e134268cc581220910b62c28d1881ef03dc2164fdf83663f7a66dc52f19b5)))) (q (q (ReplayFast.packedGroup 6 0x2bc1c8839712fd10c62188ae68c0f0d5c57085d3162110c61258b050c6a082436982931376082456c80290ade142430385cf0862174413d8b171622031c09b89829377092c0e0830102f2064c0c78a73162a2acc4bd8eb3090a3d124bec97d0c3d26d606981aa92fb07dc4be8b169357106c25684af083e108c58889fb161926364c68a7301ae097c745817b156526360c48b14930700f40fb861e92fb173c58c497b8196033c5398a570326097c03e80c7017d10c625584ad068e10c46a68b1688630d1c501834f08622c32153c5770ad20a9c75c495580fa3d0244ecbc5045205bc04a41c394e602440bc8b0512aa063c5508b1501ca2a2c33186370386227456c466380ea12b42578fd51fee2c3c1c8839d04de2c320e1c66303862be24aac0e31566039c0748a8b154200c40218df483871aec6918ac7052608b40e1489d93222be23c1c0cb14e10a76020804504e107064aa829d095607042bb84b10ad222744bd89c30486463c152878292f7137c25689bf095626ec2bf89c112e714d46b0489d853a227414e85030ad211942fb89c308f226d24aac4ad053a26fc25589bb12aa13844e0495583822c024a6c4ad096207f40f7480f806212c4257808501da008a14ec29d0f071e0c12189548f0742d44d5429d8ad207042bb82a5095612c414e805903ae090c3c1429d8aee203c14e8511129a0b2c4b985e7230d25ce2bb8511053a203c4a682cb0ad20704152897b140a090c5e28ae4929b25cc4a6897ba2a6090c89f494d838215dc8c28511129a26341628a35060125360e08577230a15a415380ed1ace021425682a51a2e1424288826b04e22f141218a05120e0bc40cf894c92e707042bb8569054a06ec25582e911f61484482897b0a6a260c82b480f895a25cc256824312fa12b41728900853b12b4258824b03e20a7417d8ad703ca287c16a82d11482090c4be429d9ec212b4258824b03e2070456a824b038212b414e81e5101e28d41808af6943f024c0f2898c9317169c2a0905e88e301b403782ba83830704238862586ba34aa238c625048607044c88471095612b44c5806900de0d941b3827d150a287c75784a3146228e42708aee943f287c58d498b9a560702408c4ab095e3ee2312c4ab095e07047dc81c1095612bc312835d063d1fe63fc835b06b22c923fcceb11671189631284ad12e518960e0899108e212ac2578eaf131618947bc8a1e8c4b264423888111582070425584af06460d3401f83e50272128c06984490ff21892513c4ab095e3de250fcb2d09962b724c5c1c1095612bc1918811159200ac2388b2106b6264456081c107ca264456d803d1a560d9458d81390946034c6db47a78f4e2d12408c56f0aee15a40e0881106ce12b44c58205089637ec50f84b10956075c121899108e22d145718b23099625ca408c811143f081425884ab03ae090c3094a0386aa0d6c5884991895a12c47a1497f867e2c3240dc4b5159a0fc4540481188e237ca3d3cae309962c8a3c1ca2710350a763d3881103ca1e0a0e0c4b10956070410281d704863e3414e84710c262d1454b816b12f7287c482497394820ba44804807841241aa0e0c80712fe070450f861304860b944bd41c1900e11c458b81c1132228f417282e9140625ca51ec5031e42184c4034991900e11c458b81c111ba1d0c2bb85031322241c8c382e71a2a21524c8c5031e4107062388acf0a2215dc25584b10ad20f944c88613048607048a9888711623adc165499188e20f942e88b3907e22a5483e8f6292ff201c309824312fe0b944824945968a2c6425a8ad0900f2bcc25684b1041207bc238850f095612bc5a28b1915a22b8c25a8a3d137628c40f284cb0346264459189451c42201c6c6833e946b05340a88d66944f0ba43a24a038486289a25bca0315d511c64d9820d0b9e11c413e8af288e332d42568a35147214d42558a310ba6137c1218a3b0afe14646b08557096e11c265bc13d1fd2386265ac5cf0ba63dec658c4ab095a0db470b4bc5895612c44a54bbd959629341c28ac696c73df454b4abd94c62ab47c78abc84eb018402e827496830c3c20a4a85a2fa28d2218c4ad095e10c41a048098812262a238c471213a2372403c4ab1012201c06f82090ade15dc256856906be36d420c8f891bf5070642a81c111f528be05c83ae943f12ac256890109c223ea4e9ca49154a0e1455044b78dae185c36c86810aea15a42bf8e43096e11944e94a03950a0fc457349e79662128459f49b3895612b40348ed486c712b4257836292f712ac256897a93170d9c80e494b8406075a4a3c0f31681250e0d181a5107124de0b1817116c524c60b6817116b120561b58db28f7f330424e8cca8f7b140481847b9889617523d9c6e90d2a1bba3d8ccbf17860e5c65a43ad875a1eca3d6cbbd073a32c23d5ccc3196e0e5c5e243ad875a20543df43ad875a1ef402b805b10ae1ec422984811a9216e43d58055008e0114020805b0b9a1ee41e784db077a06fc0498caf06561eb242bc0470086215a1d6c04700860eb442bc3db20550eb640a87bf087e1ec42d084810f5611b442b87ad06ee0eb242bd01719d1205602a80470082016c3aa80930f7214cc3d683cd07761fd43d8847f065632ba3fac5b307b62faa299c377232d0eb63d98055008e010402d87ab08da14cc1e783ac8a67) (q (ReplayFast.packedGroup 6 0x15d42bb825f083a3a8c74580bf12f62a9407e822902f234c40e28b2906c2197c5928645083e047a224c43101a62bf2218c04f129a032c7d88449086229d4000804f024e29f425884ab1d4e29b425a804d009629bc26586a309d21b243308807045240ca224c36b1dfe3ec421885090a1e0eca218c35f1ed909be1d284ad095e09ba20ec19304be02fa093c36d0c69013e069878313063ec457440018002204400084ab095e3aac3518127009e2ce40fb899115bd013e09386a30892049c20e81f708621a8c0008a270c4a2b74251804e8c4b2644351404f8c4a013c02581f3095612c45418ad3149e2b0454d81691f1a075c14982291db63e3c32c8aaf03560604537860715ad1896027804b03e612ac25889911506293c5608f8d03ae0a4c1148ad302d23b6c32c81ab13222b5c0bc85110aee12b425886db1c360b2c55782f902fa097c537441d8862049c027804b03e61a8c0008a270ff21444255850309623e7c54a841d1f1a075c149822902d6189453182451db6196435281ab02f22c2c3568f350836111a356caad157a060453e860781ae181a312c6a3024e112620e84ab09623a9c4c88ad28863049c3518fa1083b264456043b182be36fa093c0011eb212ac2578fa9000212ac25786ad024e2a447e286a30c4a25fc0008a27164a034c3fc89c315720ec42188a5c8763049c0008a270ff23f145488b2501a61a8c312897f0052187c31e8b39163a3bcc32d89c102d219341d881ab154e038c0bc8e18824f27043518001144e1fe431284ab095e0c8c501812712fe04e41f289bb1b6d049e7ac8001144e1fe43518625095e12ac19183e5081a280c20e831f00da01a44bf8139086219e4050801700e6112401489c30c463d3c55a8a6b0c6e106c2108fd3153205e4093444982722a3453f8a67131a112431b441d92fe04e40008a27083a2a3c0148f4e940b057c7ff49bb805200ac01389bb148d25fe4c8897e88931a9c224441d8002289c20e8b1a938705744e14a038002289c063897d1eaa3eaa312c6250001270e0738fc2938300045138b36937f12ac25684f4937729347d08a52883b107459449ab82c205cc55d498d82fa3f624c1c0cf14a125fe01f803d15b525f60698fce92f7142428783a91f35255659c8fcd164122760978ec6901f142428783ae8d5b0f9419146a38ade15a42ed4663825e441231ac4ab095a35320fac1f516520e5c58f44939556124c20e841f1545124e58e8423154d10c625584af00fe3974050425d808603cc08041f587320e7458d418d9d920252000c50f0aea000422d412b892e05c409881aa80032c540008a8b02563d847f5849b162104ae58a812b031a2c4412e8001151615bc2ba85770ad242c48178a57055607d453942ab8082203a12ec41b083a070c58641f5962a12b425781f5204228541a2839d161907d658a8391030a198c3568492838712b42579194831b000454581658ade15d42bb856903e904ae2b785750aee15a4858825d161e2c540008a8b006203b47f58b11027205940c686a30c6619140958043128e359c53980731fa904ae58a812b00022a2c076856f0aea2a8421c81c31f1509765878b1500022a2c2b785750aee15a424c8b1103eb3fac85841c38fc624d4080880f0386295a0c6cb0f162a00045458357088e26ac0b280eb1541059658a8001151600c4284850f095a12bc20d89ab083a2a84586804320b60d145178d66825700045458031030606145508a730086251a000c00115f1040625884af005e4622066c1fd04ba337a057c36d09e90006573800103ea03340b4902f14ad00060fa80af0c7a12ac258800114ae00bc03f8ea7158e0a5409a810101c603946b380431541000606680af1b7a033c0008a7300ea0aac04a4001800207d4057863d0082021409a810101c603946b38aa100be06340924001819e02bc6de8431012a000409581648c0f097c745416585263e3456380cd19622c5c0fc80df0412059407f85750ad22c4420a8a03026e3f0c1f7827d1626090c23e4431819a0aae114880682cb00f40b241f59566039c057863d1f2604d408082931f1a0a54563416593222b62066c0cd15cd04ae2e88b18819b10c4539816514ae01d4057866113222b64066803d02562c3c6de8029026a22740b48ac7202607d4311865b0c6e181c1558b048c0f02b41db81aa855705e44c6817d1542386c5594165896212ac7538ac70412264456c80af0cc218f407f85770ad20aac14a8fc704523d0403f8ab301ce0594080812f0da62a82218c0af0cc2264456c80cd0c7a01043038ac7026a10c4017807d1ace038c14a816b020110c64c88ad9015e19840668607158e10c452b4607808208240578dbd095612c40198f8d03ae3a9c149822914ae05d476d8fbb025e2acc4a38aa0886308b47e340cd961e12ac25880cd01a22b9c5398a571d4e255456382291f8d02be4c880ae8257181c58740af815e2a8409780e50c8e04ac0c18b148257047c4d58b14815f18d409e8b0508622b9c057897b14ae04ac539819304be02fc00b812492f72b9c104813d01fe15dc25584b11d4e3472095c635160a10c4573897b068e04f456c803d00520324055817902561134588813712f925ee0578209027a010c65b807102f2064c0178a7314ae25ec05540af895a12bc03480d701be036c5398b0f14ae) (ReplayFast.packedGroup 6 0x13ea012c66d0bd100265f884a317e9001e003870b004a00d40048293050208a47278ddb07d610c43d28813100a1eec2d1900f0a6e146414287050e061af4355866f0f9612f42168559055e0ac427383bf026236e2218c0091bb610c416a87b6886300243858ddb000e10c43788cdd201e0b543ca44319a320b543d443eb88620a06140800907d60a1c17282d10e410fae36d80098b120024140c711034a1da2004c2810012017c03082bb0c6a155c38287010d5612cc352870b0b46001c25385e3006600d437086fb07d60a5461c46fb8a3200c4019803517ae2f8425a83e68c6b10c440945578e16403c259c4310f490a06140846500121c2c72186f119ba12cc80782e30f0912ce171879085030a042598007050200d4004831308e6017c03082bb190912ce171878687cf14dc2ab428180be0174030806305021c640d2878a850312cc004828110261e942d6854d000e1c2c2d18d590e0a1c0c35e866f09f6077c26c89890f950a060038031006a18d4140852f0be217342e78bae850318d42c487710b12001c0048585094e1c2c2f1805f006200d403082bb0ebe168c1408d5921e21c0c2e686e307ce325231ac58b096616b42c48009000e0f9402f805d006a018403182bb0bb6114c73f83cd0862251c3b1876906260ef464044b3801212cc030806309ea18d439b81a50fdd1a9621887928c6b1624004800700be00c401a806105761a9431a89468d4b00c401a88130c6b13846498be9190d162616f822900120174030827d0f0e1e44003805d006a018c189878b079e0ef462a44e98b5e114a004c4e90f1a1124004879305ce1d72274c2df09d21db41718431100913a600385890e1600cc01a84490b1a131427580090df61d8c3b7877308e613a2004c033006a1e0a003c00700121a943ff86348d4b163c01a80311a7a1c2c01987a10d4a1e7481b84df0f2e1e8c3fd85370fba1c143558555077a1e7a31ac0090b1e001c31a86fb05ce204a31ac58f006600d43a38635100a39343b946358c6a0b8c3c68ddb05aa1ed23a3c70b05ce147c29b85a3006600d44028f0b206d18d6385858f006a00c469e85f9006640dc26384eb0a5a1d8c1ea874d0c6a1da438383bd0c32374a37dc033006a200c263852d0ee1198e01d866285d711e43954007800e00c401a80090b1e1f4417584651c861ffc3d242eb85d6197c2328e430ffe1fda32fc0350062163c3e842eb8e1600d40188d3d0b1e0bac32f87070c321bec3ff858f0e1600c401a83d5082e374c20a8465076a10fc3e5873f19d206843ec90890ead1bee01880351c8611943e8465f8e1600d40188d3d0e8e0bae240865f07aa1ffc678917b0fd1087e2bf8e0080130bac3b2821f00121eba10fc4311bb61f7c171878880130b443b282d508621f7a003c79b0e161bec2d1821f045200d40188d3d0de23374259805d0012001c031874d095a1d3c29b85fb0cbe0f543ff83770a620f3c2318669211208840ad474f8e16168c3788cdd0fca1fcc24085fe8e9b1c2c006806306821d1c32f83cb0e9e1f84244874c8e9f1204247874e8e8f1ad438546fb8b1e00d40188d3d0df618643788cdd0e161e746b287990f3e12041ea8dd3076a1c7484481a10e8d087e01a80311a7a1bc466e870b043e1e743d187dd93621e7a10fc6f119ba1c2c10f900f0ee210c416a8812843f1c2c2d186f119ba17fc6ac821e8f371bc466e870b0f36168c6ac87dc85d70bac16887891bb61eba175c2eb0e55251e218877092830954672492187aa1052408c3bd1e611ffe01880350b2a0f5423d84168ff7145c290851b217a200a3fcc579082d1f461ea84168f9f0b5489e47678ace15c420b464d83f20d54326470b8e161d9a358c51b0d611c2e3e785ab0e5e3ecc0d1870a8f9f16ac7d981a5033e1d3a3c1c58d1c991d9e3fd81a50e851b6e2c890e68d9316cc75646b188fe1ac2356c7b508921eea352c7a108921e920c6c0750192063405546358c6a1d9a32fc65f0f9e12043e8465f890a122c3f04643867e10f231ac77509021da2312c9210df113a628d8d7c8893164c8a54431842e14bc7df441d808a0104289850b04e1014e18280531c4619f41f28ed306590cc61ae913a84df0534147906284db350413681ea838b0ff4205857a835b168c44440fd85c621ca066c59110e6162c17188ae809f0044086404d848640e2025c001061e3dba024c04d0002033c065804f00923eac5228127019a298c527826f14b20c14265804b149203f452580e902f606b419883191f1506b61378a590846298207ec00104de296418282ab148e29840c184230c861b92025c0cf0092013c7d5812714c6032c52280cd149e09bc52c84cb01fa01044a3804a81fb000425584ad006603f43ff404b8092033c02780cb148a03345278fab024e298c1378a5909960104000856f0aea12ac2568a4b009600c409d8a5503263fbc21a8a61102a05fc101894101fb12d4526404b819e012402780cb148a031c5258a4702ba15dc2b4804b002e29540c98e1914c20a9c1528a8702fe2082025c41d14a901260698431000212c402784ab1d4e2b2c02484b5165a25f403e80c70ade14442bb8b0715fa097c2e78e8b01861bfc1658eb48093034c2188b07009e112410480d3096212ac7538431159625f40668add035a0104017807d1ace038c024804b018e))) (q (q (ReplayFast.packedGroup 6 0x1ea629c83bb0f511ee6255858d0af51ede2968ed68f6b050c20490028f6303246e280aa8f5f0d7c76741ed83f607b23d4c4a5218615523d2c0a3014a005c74041118b7204423d1c5b90e851e860a389628f3f01fc0ad479d840a0aea3cdcd171dad044607881108f330cac2468bb48f2f16bc70147958a5a086c73581d320e5001e00388148f27001c8594791800e3cb23c6c00721591b1e00386c68f17001c6cc459b800e166a3c4c00722cd118600384608f0f001c4344785800e34223c1c00714391e060038f088efb001c6fc477b800e43aa2b2c0070ac91de60038c988eef001c6b742c3800e0b0a3bac00720991dce0038ce68ee3001c812476f800e409a3b6c0071ec91da60038d968ecb001c74c4763800e37da3b0c0071b5d1d7e0038cd48ebb001c6bf43d7800e0f5a3adc00719a51d660038d268047001c0114071800e01c21f5c75907d631941c28c5687d70e241f5475996d62d9c1c18b648e9b07943a645dda31e17723abc245043a086c0ad474f8aea44ac000474d9aa235a46b2474b8aea15c42b591108e93150c2d0847f0bf633d46ea467b800e0dac33d47478a4e2582006c35700191a1e0c286868e87050c77a412b819e04aa39fc81b0001148e29190a88e3b146438e4431901210c213ac3b904e91cee1b689be8e6f11a48bc43a581b20e9201ac37900691cbe0658a8887bb0f7488b40ab819202aa395c5911ca91ca62c88e48881715a42b5856708163f72117c4fd045d1c962468e9c87eb16141fa47218b223ada124c52d04911c7629a8cd88e23164482c470b834a20ca1bfc59106fd1bee28290fa8dc3164478042ed8a3a42320c4c38505d9000e0c4812f01ca108c0018f94801b126400646ad921a0b541738908865b0ba419646a58b5e217a237c041008e06fc23746998b1617da34ac17d1725197e1e9844b1cb511be32f87cd0fb61d643fe83b70d4a11bc3a2465f8d2a1ab424286990cbe1d24237870c8db70b040ad46a58082010c35246ad8d2a1d2c0d087288d4b30640c08bb88d33068c34ac7d30ea2124432f849100821a1c5dd87c7070e3e8c5a44687808e010c0c0866d982e0e5c60d465f808e01043d84639a12619b44d8463582861014274858982863bda154c5910551155e03d817f202913ee6e18446897b1a6436f44b3884636fa04dc0cf02e2026a0e2c143038a3bd223cc17b023d0cb617182e71079000e31c8687015a000c196447782823892224c18503550e961d280c0886310240a1836708a617042228fdd07ba0c72216c3d30b5e374220cc4cd0d2a0e7a1f8c0bd0aa60bc470f43bf800e154c2da833b09ba451c8c881e91afe37dc091843c85df121488442ed819e2812158c14307fa3bd2152c5390d561a5c1dc8e3884eb0dcc29c839e8447088c51d846f120d088e236847911e505d62d7858f0f7104de2bc856d08b614142fb408f8b220a92031c0070ae615e45f59117004501860c78e1a80bf00ac74a405d8266047a01ac2230176023a019c3bd07722742018c00700e2106410585d6805f001c06f8a9f0832175a006c137083e062422386ed0dc9002e280850d048d001e00382d50015001e003805d00c209ec017800d20fe1d82017c2e7001500366ed805e8017017c2c88031006633e40ba87bb001600bc01982d1047e1dca005c05f001a05d401a8e4f0016204a006c00704e9002e003805d00c209ec0ba82b1103216ac40280070016018403182ed09ea152410081750562206400682ef0b9e341a177c05f006200cc151400d82ea0174018800d006a018c3ec833d1a7a1f7c1e687f7077631545ed8c6b07e2173463142ed82ea1e940308007001607ac3c082b11032421440684e103ca3102166c5830bd10af617a82cc82eb001c02e806104f605d415e802f00660bae5b6822d186d05d60178033047e0af40188bdf02ea2db215ec61105de0ac43a182e50ee90ac6003805d00c209ec83f82eb057a0bb4216800700ba018413d83bf089217e4019803505f630d462782b10daa10c4168876c8863146425a907885630bac66e82d105610bae176842d000e0174030827b0a8a0bac2fc8033006a017c6ed82ef0d5a1d8417d8795186a313c6c184b51e71017e003805d00c209ec83f805f0eba0b84388405f80ba018402f806305ca0b7c38c442d800e0174030827b077e00cc21687b71bb635b43c882df0ee110b617782d10ee105d60ba871087d70e1c62a43bf85d61cfc175800700ba018413d802f006608fc172877285db0efc2c8800700ba00c4019806119f21de416882ed0eb50efe003877705de0b7c3ad42ef800e017403082ed84f641fa158c00705621d6a175c3eb1bb610b417782ed08e60baa176c42d077e160c39d910d05da1c72216c2ef0e761f0c3cb858108ee1c921f5c2ef0e760fac3d78de30f2a160488643eb85ba1c94177872b0e7614dc2c084731c8a1c721dfc2ef0e761e143c4858122310bbe00382ef077e1bc466e877b1b061e5a1dfc2ef0cbe119439d851b0a6e390c1df87050d5600cc01a87c91e1a40da1dfc03500620bbc39d8d3d07d626c43e242ef85de1cec29b842d1362001c01880351a7a0efa216c3bd0a363aea177c65f08ca00c401a8d3d0e5e0fac380861705da390c3c587eb05de393c3b443eb8fc216846ac873a877f1df46c1879c8563360c3af428183ca) (ReplayFast.packedGroup 6 0xe545db42018c22162c04485010be507c60f8820122aa236212ac54f22ed080609b81f1225223bc44c8eeb08ca15cc308890507b21c1438386970c3208044658543090a22fc67487491e4e10fc10c88e4840304dc0f8912911de2264308890507b21c0c35085a30e7a0a24145857304fe1d7488e886b0d6a079447e90e50a960804472832708820f44240842484330c9c70141f1823204da029c1370432014c08cc2d110a1014e10c8137055e095438186a10cde1c1435586c50d7a07c429b82190ae615dc2bc8297037604dc144827f0ada168c85282b5231e34bc0eb85db00de01ac0f9843f05a21c3c3f4884b0a3204644228fd700a6213a08cc537226d014e27084cd226a3c4c25c84bb10320c541e183c10abe014c2408119084d0ad612a81f10e0a086409b85791ea2119429b82d11086212c1de838b09fa0dcc67691311089095610c81f1026e403c157421983e20ad438f8899112608643808cf7136235e42428891112e1ddc12a888c84330ad444c81d3112a14642b681bb03e2224c77584650ae615dc2bc82970d7208642ad859f0b4212e444b889109be39fc2ed888d087e12141dd886884331ae40e982b5112a22640f88d590e0a1c1c355861904310ad609b81bb03e2074c29782b511de23dc1ec8701065e22fa1ecc73d0b4636b481d8f6b1af21204242883510d623f447283bf11950cbe35c8e931e42236215ac1f10ada074c77584650ae615dc2bc829705120a2c80787050e0e1af43558619043223ac39a88bb0a3a3c4c1de84df217e176c433843f07d223243ae911c843315b40dd81f11dd611940e6852f0ae615dc2bc829705120a2c197872711720ad426f84e10bb622f421f83e911661d942a5821909b10ad63938519097241e48a284c3056a22ca197c1f1037614bc144828b1d263c8428c88d30e5a3c4c1de86fb09c242fc46b831710c10c6e3089128856b1dc488e42af85a220fa0f8c5730aee15e414b813703e245443088d13102d07c60dd828905163bac89481d308ca1844482874511f6146446187cd08f61bec46e8e9306261afc340868f0db20bb485f88cf223a21ba09bc28703e222bc44482890af215dc2b9827f0ada229c09b8611116222b42d1867f0e0a1c0c355866f056a0c6c26f85db052e0abc6a281df11521464270809309b215342a5885b22d6228218dc579050e0a24444867f0e0a1aac789889e856b15e414382891112229c0f888af026e1844458867f0e0e186438286ab115a10fc15a88a3113e14741de84670346253485f84a5104a22944c1885a856b04dc2bc82870512222445381f1115e1844458867f0e0a1aac456853722aa210428f8559077638144504137850e07c445788a711121c8c14485790ae615b444f832f116219fc38187070d42186421d81371a921194451831b114a0ad4450848519d2328c21f877a856b0a1c391877711120a242bc857304fe09543c48093056a216a18dc8891162168c2408d0d1baa328c19388a107960bea0f8c287114e15e41438289111207c4458867f0e02185c38286ab05160f6418d46b58e0619bc157431b915a14dc18d467f8b463dac35a903b10b61204412898311490c6e28d82e71c86210489988a883e30a2414582870af207c4453831b11420f6433f82f710b622b428d83bb217e1b5c345861705ce390c42088a91c9e0c3c811889e8cff0a1c21dc43b114d0cbe453807911590c6e14388ad050e0c6c17388408637153c14387230ee20cbc2bf85811152228c727867f063608743b7432f8af20a1c1458289114e07c41ec87230ee22224197885b05ee10ee0d1882487b31c8c2328782865f14ec28d854f1ac217a426f86f9194e19ac36286ab11520cbc85f8093076a10ec74641f18ae60f6442d82870ae63d7445088890512026404981f103ca22b445383bb187e3bc46224983a18a22c4391848511421e24677497d86ca0f3a4bdd18b004525d614c8d228d0b0dcc1c5c51d0d561a341c591410aa919fe255852d0a290cbe29a85a709c2155479b84cc862f153473c40078082001a064c0c900050c261b385c10b963f7c2bd840706110c1618286850cfe0c5c197496f86ca3c0a02ec0e906ae0172221c139088519f62108e7106323f6a318c67d0c61040e21080e5020525865cc818117f5253622089b10902340a4a3cbcf02d22d7a0f7c1b503dd24b60bd818117391fde6fd87f7068124362d1859f0b4226da40ac3bd1029242606b807090d3340c67b484d8366076a3e4c16b0f9106a60d48cc290670ef41db88ca903723bc45c83b9118d20662c284b8902f15cc144918f1b9520561dc896e902708b425a87e8901b16bc4fb48098066272c4f840338066271c1dd89c4900b12146614803893a126c65e429d8a0e140414e47ff8366131a3fdcf6909121214240892c8fef007c01082908fe730040c08b9e8fdf01bc03584528fd726bc0f289868fd325d40d2884c8fcb0a240eb47e187b643da3efc1550ebd1f761bd878c8fb715ec207830f00011f662d58fb2853f460c2c8806b040a0a7c69642c780ca0aea0a6c28f029a0b1a3e8c54121c11f364798905077a230a3e5c7cd102e0ef43fe47c982de2d423e2c06d1cad1f0e28e83bd22850c862948558804b00944d8430986120c823ddc07702ce052210cc21704311bb606e907a80bb04cc22386ed00b9)) (q (ReplayFast.packedGroup 6 0xddc7a3864d08be27ec0c884b8905328d4624827b1f4a3ecc5c681fa8c9b06fc6118fa51481188e2a8827b1479138e284850f0a22140c23e8c9089af050c76844b98a92135c84280991fea40241d742738a16117a11ac92d17fd08c61b38e3c83f720a4415882d105e1ac441b41eb930e060c0bd8c2683931b9c5e9815f16a9031e1fc8462816702cc063807f039210042dc85d1080610141fc862d1f4619e4766806701b611647db857b01f607ac30282c11e8e08d41518a2f189107ae04c91651eba0d0c81681b3144d031e0e480b308060fe420085cd0b72157c7d184632162141428980830eee3e5c0508067138902ce0e483f90806031c68f8e2d0b9a114484281b5016626bc0fe827303d502ce0e483f90806031c68f85cd210a06d4200855f0c2211442e885490eaa16c47168405047e3cfc0fd872b00e23b7c0598de504620b5409b423185ba08c211ec2d305d22492118c1a5033e247a083c16b02de2d4a063c1c90806101408385cd0b721744696828b0c46031c15182a708a2113c49489091f5e27040e684590462181410ecc7b0f9228d20e6cd2d0eee06545c68751034a1c32083c1c908062b141fc84010b72173406389b70016459451890810af61744227840507ca3ebc231860705822704517864c818f07242018a47147a4594518823f07f216e42bd8a4108a2174422784010b9a3b0c20283e508c60b0407d88bb141e0a4c0e681ef097208740c88a45137e19440638c4b17b205ac2718106843b056c17c821d010a08f2522c1911382038403883ad18920b4c51a4a0f85823f9a4c1c4af0a1e283a3b3cccf0ecd0ab689680a083930ab40e4844f1eda153c85c42ad83920ab447ac3fd19e11ae625784ad0a1e0d04410456d82de2d82273c87305aa2212271c4e709c623d2156c4510b72174422785cd0b1e07242a786b913063ebc52283310ada34b46fd8fd703fa0ab44849082948b308c0df9081040624224c1c23f14822084198856d1a5a37ec1568fd69043153c20446b98b9a3b0c1fd8cf088132fcc6114407906e0b8c410431f904e0ef441741c98d721734522855f0f6e073c0e485b90956101c2048451089e260c7d18071013a0c7c07c883a93070f142e886bf947628d462446b98b9a29142af84090f6e08dc51d8a35078a073c22784511306242425585d10b1e0f941148a4b0d7e1ae2522ca550ba22b942dc858f14aa293c5228eed1b25295e11f8a4714890f0e5e68a3481930f0c6338bdb174a2d9c62e80c9180d159607885650a2929562dc85d1089e163c52783fd14aa117422d808d0a0a421a52acf53148a08dc57e8fc1146929462818511048d293e227858f0beb0f5482785f4949b0a8c14a839494974594524c50b1b25131e2cc84ab081229142634a478a0614441224a45828603c477081c49483141472f4a3d8a02414218fc3d7063d28ee0b7816b02e62d5251cc2f5033528d640d8833077622ca1a1c361068528c609f86be8f833fcc0cd431f8b324634011423d8aa209aa00ac0150f820c7c1f587c6846b08f411a4a2f93320b3c4044a2780460f5c1864a1f827e3fca4e1c13513850a5661d829517c527168038ee31389287646b892a933343e41dd8998941f0d046114a05858215ea501d0851e9a347a4fbc1bf06c227024e5c001047e2944577881315851fe62b4874e8adb15b43fc40c3895e376203ec0d500fa030c75f49bf807626fa4e4c185170d27062a783af037e0dd41a0498797f605fc60448bd82f6060c61548bb826a22ea426c987117a0614604412b830604aa1e1c9c10785076e42681db138b12c42bd49c186a20d6462c464d981a2f8c6468c81187619345b749bf807a00e45c449bb8706283a4dbceb90406440c80349af808a07f4038427184420bcc13849899756060460548199032261e45e8b8a8f830ef41dd87c0900712742518c6e897f2ecc0c08c128353200c0d441078052041a11cc239097d242602089089307031c464804100e106266148b6d0312316a1e1cc6906aa31521e0c3c10785258680886129253080c10482a291ef164415b85da8ebb1d7468548d7877a0eec49448c9819e034c0658b4684db0e5c13648bd8302060c5d448bb82622f2244cc2f70335219e02080d500e121861cb8960907f20fc8678c6c907f128c24f8c64903306046024817894231aa1b4c369060e0cc4275833e8f9b20544b483bb12cd02de05b80e08d732f8c5b78bad0d7230323bac54d21351d96617817b18391c3e2a4808b0ee909b65c18181178d02ce05982f704d90d76023835d00e107be0f78d171a351afe094860316f11ad602286b481873ecc06146b980ea0c5235ac76f004606bc68d4681830a06045e5467f81b225f2331c2651dbd190609f81288c5b3db47b9836b0829188e2ed8451089604a22afc52d09fb163426044c3807600a4331861507ca1914229841b0dc912ee3728e9b1dc9034606886150c4618cc3168ff9076e025a14dc591053615ea25ccc3d03ee312a21dc13f0d8d109e7318022884b05bc32042c58a960b143b2857321350fa6752887305a220f21e1cbfd03022e6a1e0c17d02f62e3a1cbc17d02f605fc5ca4003873a000a1cac3951222069441043958346067c43e432f9216069440e4315939202520bbc3f3071205dc45a40c9873a032215acbab072e3182157c7ab0732) (ReplayFast.packedGroup 6 0x10041fc8fa322c6019c513830d0ede37ac3ff84f485f3005434a42db92624362122c6ff0ae233c210ec84d0e19031e00a82db0ba6087470382f904ee022428085910be6031c23e824485f30054044821d05b60adc0638d0f0c450b6e00a8d07018e0224280821d0b2217cc15185ab0bae38ec1b7820709ea381c0e98277078a0cb216bc51b0a3a2302062c191018909b60b7816b16b1087600a821d018e381c7778e8f08a5091600a80c71c76341c1a185ab074e01e4136421d802a0224280881f018e11f400a80890a1a140412280c994760872063c015011214247378e070b560324063869507f21ca417c40c7819216ac2c780150112142406380fb1a0e0f142858e3b0686381c1ea81531bd2364c144840112f6016402a827b0c8228d463540c9802a031c06485ab0b1e022428480fb1cde1a541fc857b05823832064c0c7002a39bc0c882f50b56163c044850901f60ff468383c50a1a140471d83431c0e1a541fc84010af63f9c839827705b6174c16b80c885b70f1416d8c488d2b292404440c7802a022428580c7107517d60b58bde8adb2db40b48bde8acb0a340114531946a2cc2271c0671d9905b60b68bf702c62f5226ecc8310820b9c45743f387e631e20e4cb3f02c62afa0b8c6e70392058c0b88b4a88070bac40e416d82ba05b461843f39886132c63043c39d4a0b944a943a786ce0c94229858d1b750b6e17a8a2e8063036c01842ad840a38ca136c3c507d6281c5068a110656318211acc7517be0fcc62d417d82fa2e840c08c0283f745fc63c41db878a00546d281db0eca07ea0edc1db046902fe2718a35055a3afc136816d017d0b5e019899905ae1f320bec17d02f62e5a06bc0d700610ab649881c8846b30b40ae8bee83b705b40b18bd0817f08d449686948167270c5ef408797be05746144015802a021c0a18564802b021c2b68014810f021c1b586bf0c220ab405f83f90806021c1b583c3074e00542a780b30ba216e48b281db079e036416d41db85821cac2bd87b903b608ca05fc08706d617d435f4087855a0f0c00a854f016602fc3088d0f09ba173403685b90b8a45940438f47010a387413290851306422a043ce77010d02fe15683c3002a153c2dc858f089e459476583f90d5a021405f80f90db502fe2bd8d1f1305021e2a786b91e8e021c05f8c250a6102fe2a789f7010e02fc282801b0ea627ec41045659da20f0a156c2ad0c2211f4156856506d61afe68783ce8acb159400a83c303221ab62a78f468acb36c400a42ad802a15b4156423782e608da156c6110bea0fe4201856506d600541e180b3055a25842e6860305ee0bd40c883cf0d72015407d857b0a66054c35683390ede280a356c7f70d5a320c09b46ad84ee19060b5816f169917d676580148acb00542b2856d880a23d22b2c015078615b423d85648adb00541e183770a9e0ea41d7819101321d9c30745658a9e25840c88f46855b3a5c1bc80dd05590de674b854f075e0de405144dd88a60ddc3a944c789c2213a1e1c3c30c2211f484780148787258c00a42ada036027c00b82ac802b00541e181431da2005441483c3028616e469a810f097312c42878427802e1d6a1fec18f074d0f0e05980150c22174468787ef04fa453c052832d88fa1afa113c287044d0ab63208194852b05840b9856c84bf0b4c17482e512c906d626e903d036a347a0e6c1cd1a590876196885305be22120a6cf3d029a109a0e6c7e50545005605980150146005c5ee8e9720c20f1422885d10252065443084e3189100561e284510b72174422780b3039a0ff4202821d1a4a00546c9837b0f1a016402a827d1891005620283fd078a364c1bd85050f1a131c02c805504fa005211bc16f16d508760e683fd080a11720e6c3c50c2211442dc85d10b9a163c05981cd043a3fcc11b83f904be0a546c582f7055a181c16dcb8d0d590ab61e28c48852b09dc62440c984ee032212fca3504be362c14a425f84ee097c160829585a6202212fcd2d0af61ee40ed89ca846f113c2c7874f147603ec1ea8d930bea37a42828ed7058206cc3c18713075a0b6c3a0421d878a174410e41cd878a17442e6858f016608dc41d83f90802118c282850f1c1628c42128a35189209dc17b825f149a07346e64237a2ca142c06380b322ca154413b83c50ba20f0c63d4233950e0e52088c76f1a5902ce25c80b30ba216e42e28d0f0fde1944414823702863b4414a8605055a01f4494898720b608cc11d8b8d09c62bf42b28110855b050c36385c50b720ea40df85050a1e020c1ba8fa5022203c471f8022852b184423e8ed11b5108de0598d0f09723b3405984b90ba216e4687865111ae08dc68786050cf20ab211bc0b3097217442dc86111a1e19442e288d70fde01f44948987046e353c1518d8b1b4a2e342718295122a0b54487498795ca31245188b8d09c524a60ca8fb31462353c57248d79a1e45947ae850b18f63b341648463101215e41678d2d133122ee50f819a9053016c02b84528c9b071c01144b9816612e40a18ed10972050c0598d0f0b721fbc45d827b1f66369431191650d8e114c1b5864d0c2217443d18fa7105122ee25c85c50b72295a271c8d7143a0ee449744b98166343c32880b31a1e1fbc31191650c2217142dc85d10b9a12e42718a308973343c23e8a3b0fde188c8b2904f1052))))) (q (q (q (ReplayFast.packedGroup 6 0x17443d18425014a02843af907b00360064231902d17ca15e469690068393105c0ed8829039223c416a8787114d0726309841703b611f40b681c90562117220bc1db09ae105c35c8461108f0b3c43e82d1109644a42e880528d73076c26b8d0f1d9a190220bc7ad0c26076c157c4d71a1e11f420b41db83b6448415741638c2630cc0b1815d0d710abe30981db12c60f1415788211083206c66142af8c26076c4b183c5055e20ec20288610f0e0b72157c041055d076e41681db0f5b23c40aa87ac88c3055445343f985f6066a0edc8471a9225e40aa81db029e0f548278d930a0a144c5208fa308c2269a0edc8471fd6218420083f9134e22d40ed858f0bae170442048b5943e1164817867903360bec6c682dc90c305ac5fc476d838237743b64847905a184a410c9630f7d1f060b7816b16ad020e06d808285bb1efc50c82dd13c620844fa41998f820662420ca471d8608fc7ef857a81073b340508083068520fe2bb876d216120ce1748a3681633504058482d88f63342157c047055e1f4a2ebc5911a5a15cc2eb48218916274225ccbc1097204a23b0c56b0ae2175a3afc5050a1641ea24ac75f092a1d8240ac5690aea2d04000429b948e0a6c11f48018ad215dc2ba87da841741ac403820b0bb51ffe16a82e3121d1fde1688fba8feb1d6477347618ec231ca3f9c3a9206a06fa3f8c6990c251fa68cc8c2a82f705ec2e4c8bd17f916fe2e485be82f705ec60847e58d022e123e6cbb1030230423dfc8f311be122c46347a5a22a17ea3c1c969102a25da3b0c49f18dd1d7e639849b18d91a7651a87828b8705bc0b98b7c8b6f05cc0b58bf68a4b16842d188908a2f0ddc1e245078b8616dc2bd43eb87aa396a192c23b0ec10a5648685fe84c7141c1354237967e127c59d415984c6056411b875f0fbe055c66887cd1ea21a642c585010a2e418414a8a3b11e6237c47788eb11a622e4425882f0bc60f442d08537094e1614189848f0bf60ff4382870309be3f4435e86e30b5a1364292827f0bb634bc43e82b9056e347214ad0611ea2043c03687c5199a0c9414a82e507d622e214ac90b033e212a11bc26302b233443e6823708d60a8c3d28294846f05641318cd10f9a11ac8308a3b01da043c666823688d7431c453432f8f7e1f92139c33113f9098e23582630ebe1f7c0ac8f510d32140428b852f065e165c1bf8d2f20c2055c34e872b147616ec2e784d91286068c7c2882d063e1204139469d821e1f14666883e865f1a6429781a3072a0b7c197446b99a20562131c1591ea211ac3f489eb19a2278422089f9139e1a74233831313b232a41318cf08fd311ac3e6915288d71f343f48cd108d6257417288a488d712043f88441198a119c235889e8fe3256c17288a28fd333447a882d305a2212416887e9094e178c2d084810bfe1c0c42383d10b0a1b8c14289590dce255a3e6c58b21311b9e1de84671299056637387cd0ebe05540ac81571bca269c4bc82e9050e1e5447988df11de20bc3c888eb1b36146c38286ab0b5a1fc41f347cd8dce44023d6c7ab21bd1b9e30987ad0f99137615c86e684bf097c26e47e58fca126c24e8cb88f7f125c3df47e5997e128c66247cd998e126c66547ad892e1eb23dfc49f094232ea3dbce8f1c291eb624f8cc88f570b5416988f08f270ba416a88a68f1b21f416788a68f030bc43c047899d2e43a20b4cbf902d22dfa0b1cc3302c6332a3c1c833117d13d68af84f4871300041c4838314b51dee000835506922c823b8c50f0eda338a3b3c041008e06fa1e0c15b07811d9617a90da8e9f069445a46ffa1a2271a373c2b700e11b6e3d3880081af010406b46bf866e008a35cc40517f1190e26c86428d5f1efc25084971985095e12b82610a291ab6666911d1d1d16262c48c2103022f0a23cc0d90ca10e5e1cb87f30306272223bc0e908f10cb619686ae8893032c22443fb8f123392118c3fb046107f60fe8d6a8763033c1d840ef81de11da23cc13108f11a5628d914484ab0dd412a436586ca0c72158c571056114fe3fa8792839f13cc0e743dd86ea0f721c6c51d071913e629d8e60805f0dac017422f89f208ba20cc53f0831188e2c8877a88d3228c4538469115d16260c1818517250ebe0df84f5075e011c3b844c397463142097c12f098513d60df880f0855131e1a78002884f12844da44179d9a0b6a1ebc04700460f5c1838416870f0e1c65f8b7b070a32aa1fecd591aba0f9a1d3c4af095a143c28489fe870f0e1c5b9838316e90e1e1c38389194909a6280850704d10a8e0b5817302c22f4a029c2a300a634b20dbcfe7052206dc12042f985820bf20e7c1cf0f6d09ce29b890d03bb3bf42ac41cd898e1fa2063c1cd03b902fe49b8b7d02be30c200ac0bf002a022428485ab0b12005404480bf0a16050c1398d931da102fe05f813f00860054737808902520ff4285801d084d02fe00a80890a16140406380bf05f2036c766881f08fa0d0e1ea8462865b06140c18b9685f3005468380c70b5601f44c480c705f2005468383c5002a38ec68383430b5601f41578079125d076e2e98c4c817f005404485010be2142c68380c705f2364c6878ecd017e076a157c2af0f5a1eaa17cc0c70cf2031c17c8d0f1d9a065217cc015018e38ec2d58d070112163c227807d068614042858509032a01fc07d82f91d9a) (q (ReplayFast.packedGroup 6 0x9b2148c2c70b963b341fd417580fa17c406185b70be239d40b1c07d0be2030c0b1826c82db34f41b4842c82c70f0c0b182c71d99058e33c85f107860a442d7807d02c608342ea81750b1605b21e1c6eb085601f42f8881f0a0a1bf41e146eb80fa218c215c5f100fa1bac6e480c3085611f48ba8a3a82db11f40b646eb80fa3132371d02f04d910ae23e82a2881f05845ea43fba16e17ca06dc0db20f50a4606185f0836f0f4c3ed840f224a10da061c5af1e92203406141238ee226541fd407d8be2048c66b850500fa1fc2091c1b7024601f42f8861308f617b42158424836f05540a785f1036e17bc2f685af10ae17c41ed883f195a0a447f390450785144e3718106836f01f430941238cf217c442b87710b5e144c2e28cad05b61bac67181950a0a1d7c8a48123036d1bae2f888570a261dc42d785c5195a01f40a782db05223f9c30985ef208a4522289c5f110ae1dc42d783db087210d4091876b19c61414289850b06f60df43af91491f2e008c03482db1fce06bc375850720e91dae2f8807d0c2605541ed85af0872048c42b87710bde17b48a48ecd195a06de06d81b68dff008c3b189ee8d7f1d9c35f81be8acf159c2b58438885716bc35c435d8a5e41820e7c42f0855027618383311f46073c50b835d013a008a371c49d0f8113f627584fc8d97168c6e385fc8d733ddc08a8e9f1ee2424228ac2430a2918360b0816b17a1066e170860c80fb17c403e81218c223ff4672818f07b620348b8411387a6448c85d407d8c2201f2061c11502263a7c090407d8be21ae4365807d031e394c35c847c80fb1ae43658f910be216cc061807d05ea0f6c66b814f0d9210f41b085c50b9a280c682407d8b66066c03e8a3a818716cc22b82bd029e1b2421e83610b8a17340618a03067d1b2e88785f08d7317c41e9880d085a163c0918f490d3634f42a490d306d2280a1e1c2d307851a6e69e8d3f0859145610d852f147a290428a441387aa104a163c067058d186e0a284528c1b0b4c17489968be3069407f42138426179430e44ef87762532276c155224112e626f8f4a88a30edc3ea443b8ae233ba20cc5e30a8a084436544178146456c05243f99ed6350c6a942db82aa1da43b940bf85b63a0c05f43358a960cd4276900a87ef3b343e443f58f0a1d6a0f3c1e709de41d209ec13d17810e1e26f84fc85bb16042bf89dc8107020c07f82dd070e0af445343879e221eaa16ec083057a03fc16e88a7010616ac07f88c711be23b47d988650c36224a16ec0ff114e020c87e8e3b0c22020a07fc083040203fa0cec6d920f103fe04182bd21ad020e04180ff02aa1ccc3c340ff81060674453808311e6237c2d080ff11de356438286ab0cd614dc86482430a5e22e428e889305ba219410b8259226619a431742dd91de22e428e8d47217e41e40f281df1036137c47682b18a9641d2157c8c710361f52141c2cf10f903fe07f808321fd06763c68083833a020c0aa87fd0f0d0676041819d02aa39ac17281550ed61e1a0cec19d05c2268a0cec19d05c226920cec0830b42067414142a585e2057a141c08302aa14dc6ac87050d56441c141855919de0ed42bc87670ee50a0e88385370ab20b943c1419d82aa168410d82cb0af2356467787050d560b844cd8d911339057e0aa819d0ef103fe0aa815e81070b4c4fa808313b627c429b89e307a216842f182e105ca264c4af89c70a3a11d44d6900f0e0a1c0c35e86ab22661a6c4e389ed0dfe129c2c28e930dc60fdc0dd827f01fe346a12cceeb0b5a0c5c3ba84550fb9095e2d6854d03b7147415241c986561062041c2d321ae38142ca808308f638dc71789e3138e27d44e889f1101214743ea8d6501261c1435590bf226a261426f854d2015065e2b7880082e3184c2ea416992c218320afc9a71cd625e2041c083002a23bc51588330b563ecc4c786111e2239bc71d8a1b05ea28cc4dc861b13e105764a3815f02ba2d420b1c6d30329020e0e4843f010623cc46f85a102c6343c3f788d304f60f440b48197022e10ec1e587bf1b021e920b4c15509ae229c42390fc82c7020c0e4844f1e06058c89089631042184c4204163810620b43d640838392020c0b188291a1e1fbc13d827d032e3ed40b8816910c611f20b4c13f0b72171425c4163810644844b1816305d22862041c1c90eda095c0418d0f0fde09ec13e82af0a5e076c2f8408384ae072404185c30392020c2278f0304ae35242c7845102aa3fac0b482dd211209642e080d71fe60fe212cc1c91a92163c227845102aa09641fc890901ae080c2b982a9134d09662288ff284af1db40e486130b8a20b468787ef04f609f4297909903b7116412b8259117505c66b881708393105c0ed8d0f105207242c584610562234c4778651117214741418387028a174c229836718b63824879438791e6237c2d08c770f7e33bc8448d590ec2219438284df23010a0e2e885cd0f4623cc46f85a111a60f442f18d0f105210fc32888b90d720f845f28e0911d60a0c847845f0f7e1d7c1c3428388ca0fd4029878710fa0a0c45346b988c61e1c3af8a4108d511862ba856f107d0ac60ed8d0f039220a43f78417056211847da81950cf237c2230c1c9082e076c4148d0f0fde021c158c58b0b7211843d182b102e305c43af845e8563162c2f782b088c315d441f42b18b9a) (ReplayFast.packedGroup 6 0x15a4230839480632c0c017c10500e615bc2b485d1028a174c10480af1f4200c406f8991005e1b1c000830f095612b44a286da8063035c03985d10ba6049c03985d30ba202bc7d08569028a04142b78163089e00c20b1c0730ba617440578fa10ad20514082856f006201cc28480d7015e3e840828209028a143c034827d14a23b441924127968a2cc459f84a10fd900c60188a51024d02be2b480730ba20514082804d0ade035c3fc80af005e279c14d40d7820a12c42568f43041201cc2e981450ba201342b7856901ae037c01786c7032d035e03985d3095a12c47a18105028a15bc2e885690a0617cc0b180d7095e203c19f804d095a1e9c29888fc832f12b43d3873882c701cc227847c824f00042558b4514ca204c568410580e62bcc2e88ae4815f000425581c080e7013405786a31ec2049c082873b00e6065a082c57700d6081a039c1271ec202bc351834508ca0aac07684df009a12ac0e188c908fa0f9459b8731020a06ec0394127815e1a8c2bb8d2d1f022a1c0268351024e2054000830f096e21e2082c8eb22b223c2057c1051ec202bc7d084ab205e294465883a6815f04140b182ab095a12c40a08f431f3a03b47d0804d000212ac76883e50386294446480731ef63dfc2e781d480e72944000830f009a12ac25884af117223ac399884b177a008c0de822d00e6297409c80ae83873d7c59b873282c7070c0828fa1000212ac0b185cf04163dfc52881d59f3e204c0ea420b838604147d0804d0a2215dc1658a5108d5065e0cb8b270535070e0b185cf020a013428485110aee12ac25684b10596070c1218611082e3a5c15b8f4322ba09ac17d8b091fa22c2a0e1c1051f42013400084ab03863e7c0ea84b503b323e416a88a883ab2b342518aca8387013487f41639ef635c42b785690baa137c02684ab095a11943af88f111d623b42bf897311dd04160ec85cf06da0d4440a804d0a061a64082829b078e058c0ea83e9148d058e2e7856f095615a4528820b139504161b68fc506a208cc0ec825d1f0e070c0b1897f01ba140c34c80490b9e0134000802d061e15bc2ba84ab095a12c42b4906f046e08144e28ea705263d0c569861f0c7a04141b1849f15d50d8e02684ad06c623b211bcf870386205428885770956140c68d8241046e0824309827b078e0dbc707873f1db904160008b351526041455443e98ade037c104861304f60f14866870a878f2cf424f8b3886df23447ba8954846f205425588d311d6237c39f895483b30db411b881503b10db61198351205e12ac1b785cf06da090c0ea83a7900e272a1b7c503103e0db2119cd7106a201342b785110aee140c2b4836d04860b2c2f985cf04160754119436d902a11f21b1c001005a25fc0b18eaf07da36da1a8cb37102a013414d431180023eec7e48ab68537000425590f511a50756000830f0a0612c410281d4846714442bb85031a3609041f441d9809a00041878b6311a5070639a872d06261c9a0b1c1630001040652885110aee3494165825e815f02bc0268001005a187c6db8dbd164a400452e40e3914a0b5447340af80020d441a98b24809b02bc000830f0ade14242ba85770a0612b425884af02020dac0e0804d01c63e9c26b80ed0556112c0ec85d10b9a3ebc047829b03aa016403380230bbe0f1a0ecc0af038201347d38feb0b8501360e080af0202013481789aa809b101402641c182023e648178fac82030404057850f03823e9c26b8feb1b250706080856f0aea15dc2b486eb2161040618880af0ade14242ba8577095a12c42578569020201f40e08beb089a3e647d68d2d09ba09747a180d5075e190a0e0c5f1020302bc2b78575095a12bc080844d1f323eb412e843d067e203c06a8ecc82033e6405781010ba23d8427185771a5a12ac25881d9046504060578509011204040e04311815e143c2e9836f0b9a0c440a183631dd2114a1b1c56f0aea15dc2b48dc9081e42c2188cf991f5a01fc2154101874e1fec5a140e39eae297a057c0e306223d8415580af0d46040439d836d03eb019c1e7410180020c3c2b78575166e203c1b1843501fe416c2498935142a28340fa89d3030629ea057c0e31ec20aac18884ad096215a47d0907d07ca17647a18f9d0cfa02bc560810100861184736410180020d4c2b785750872012408081c3092502be33e84ad01c63d8469182b7095602ba33ec0e31ec20aac25684b11e863e7400083110bb20d4c7d08a5120fa0f940168b37119219f456081391b6d19f628185cf103e25e2188c0e30ade142428785751ec20aac7af825d00b6011c5f5849307661f8c77f8b36840f081c18843458aee12ac2588243231e3d6c188c08f1a490406000802d02721aa2071c50f0aea116c7cc8f61102a15bc2ba84ad095e013412e8b37087203fc07183450cf2203a071c5750ade097421c8b37102a0004284850f09560ea42498ebf14521f8c5108a15062204040fa80e314ee29ec53a8a690cfa29e2026c04d08f91d7e28185690be51bae7d18f5e8bb305bc52e442b93660282207c56f0ad2135c83e85d887f7016c02a83ce878704c454e4349803a043a148ca3d047e290469481d882eb05ac207416386920d4c58e414d81da1e7a05fc14d02a2008a03ec3fb00fa058c05f85f10786058c03e829102e90fee2f8807d0786058c0ba82911eae))) (q (q (ReplayFast.packedGroup 6 0x1cbc5ef81350c6e18fc035d095052600ac3698c4c80bb04c408e4051883e126402e403f807e07cc033806f1b420d2c782403d869601ca015c179189a01440b780a518c231ac069820d0266081461b802b00ce01bc0358759188600f40f980b318ea05cc40b8689026204e409a8c0b18e22f7c07584310816316c0fd84c5137502ce0f980671d9a30a40598131027204d46058c711f962f7a059c0d3005600f430a8633131a12c2052cc4d02de31ac069820d00a204cc1028c370056019c037806b0eb2310c01e81f302f206dc6d0861f0cba19841188ecd18520294802840d07ca02ca052cc79186e316c8198229014908c663a8173084d07d624e8c76836f04c409c8135181631c47f68bde82df01bc0fa413398f20d641aa8c6b1ee6316a028c13300a231da099c16f16d901466268b6d019e081461b802b00ce01bc0358759188600f41068c7903e605e40db8c7100a20d541a78c5b18c208c4183813320521172099c06f1fc6006a028c17903e631341068c7900ce01bc0358759188600f41028c3700562db406781b718e2314c028861f0d1236f424b8c75026630a40c78feb181604bc5ef413396da0bac7de405180a204c409c8135181631c45ef8061032603ac2188c77185237c426a8ed91756316c20d8c6107e604cc1ce8631066506de09c835b09361a22099cb6d00ee033c7f28fcb18e904ae614801b98ea12b40b980f3105e03cc0b98c4d003604cc041841b036e2f7c44e812b181506de83e86bb0d06174c81b81fb11d504ce00d8c4d02e631d40798c71093e08d460584af18ee107c43e8083026616445ef907d12ea3b2c0db44af98ea31c424f817307af03cc4174235989a04ae0308c528037314c1498c77189a01846058d2317be05cc07982c708e204ac372841b083e108c6388c61028a174c2e585c11ff61e7407d8a0b0fea08d426281fb003600841eb88d4825731340308c0b17be04d40b98c750c8a195c257812b096f2eac33c8b6c82e705cc63a40f381e6302c0c18c7682ff07e40fb8c370cc6310a079c17918ee05fc61480f31c32313225ac131026a302c7368bde896319e45d544af892e1122256c49718ed12ae3368b948943084427c42519136241c47388cd0e9a23fa0b3c1670fee1eea039c0750072033c01380730d1107962a081e504a102262858088820708cc69d40db8206036a230c5af101a09ac6f74445889616bc2c783f9076708cc105c20b1c32427a156c7b90b1a13147a5909f04860ab21d4c3b30cfe0ea2215c2f500fa10ac07f443d88c210f451283ff11a60ba4511443d887a276c22289330106234c24ac07d050e3cca222c8d302f217e4222843d13b60b8417289a1214625c2249c3a10d2e45ca222c44511a60b844d0446192e20b94469444f887a362c4ed4445887a276c82e8933033e234a21ec2d311a510e62d782aa885716cc3be44198a32167c27083fc882f28340d288b6881f184480f43ff8c22218a1fcc5af0b1e0f4c113404f90b2216c1f4886f10ca013c38286ab10d614dc42e43e987d23c5443243e987d2216a1f6ceef1e050fa630882d510d90f6614c83ff06c508be1178418826704cc07286e507de34421e3cf47037e152c4fd43c3971e19e45ad43a78b1a13ac2968d72874716bc3b1826687131b8c0ba41c98b4a07220e1cc0f0385073e1b9868d1e31000600081ce81b7000406d413d800204f21bdc00113290dbe000850686db00043054363800233ea1a8c00121b90d16000870e867f00043f0430980020c2214fc001053d0c9600086ec862300043d141c580020712182c0010c690b2e00086a4858b00043a142ab800232b2154c00123050a9e000916085430004699408b8002022a14dc0011b1d0a5e000866884d70004150426780021ca2040c0010101097600083a281f7000407d424380020a5a11ec001088908ee0008d34846f000442f423380022de2116c0011bd103c600080f0844f00042bd420b9cda05b2104c5370a7a28fa103c2d51145080e2ad85e883cf419425f41d58002180c50241c3803600841bd875a817f3cf405f41c18002050471385be837b1ad482541979aea1c520c0cc1f030a060c5c840b1814a2f7403380b082f70ddc85341658562238a0b1c17b02fe1722096cd5f099d02c633c80a3014a099c00c80b0824f1fa40bf818517350436735822680c70ddc67e828d00c504166ab8d790b46225a081c23b17b9040616a88a081bf15141fc40d7887e1252068c12d0e2102be29d8d46813715340f3407380720342027d00f07b101361438790809704e427d40499e7a0b1201bc34d020500c61aa8304805f03940c08ab0805b08f441b82d51049000603981051f5e04140178577009e023c5e28229095612c4753804d00e600c42e680af008a035c023877b000200b401b804300920f0c30f804b1b7a037c7f58aff0712026c3e384a114b5037e000802d00920f0c30f8dbd0622294a027c105005e01cc01885cd015e012c02b804e809715dc25582a705522a1c3c7804b160102be082802f0aee04040478073015e050c101867b0a06037c34c8031009a12b42578d7105563b44407844b089e0cfc309801511ca23f4465832b15f50406082850301be1a6403980af02863ae40868101002e3aa206fc07302ca02ba06bcb0103ee2b52057c02f020a0a9c54385770552) (ReplayFast.packedGroup 6 0x12846e082a907c61934425405191de22e428e801b0c2223cc29b803f11be464c38286ab20f2137c332848f0b4223b47e884a90a56329c76b884b037608ba025c01b0c2223cc4778537007e237c8c987050d5619ac45c851d05a2212c167887d009621946c89079015e231c26f81df194e0ac47e8404b8c2223cc01f88df003623bc29b919305a2212c2978f21059e21f424787050d2e1aac01c821704b24474124862e807f162c45c861111e623bc21c803b05a2212c2978f21007e224c0248865042e096412488ed083223aa024d00f0e0a1aac6598d91028e3394463403f850600ee47788b90a3a006c30888f30e66229c09b828f051a21f444982df0b46403c42587050e0614bc37d86970d5619bc6eb803b223a0c5c46388ed0922133c2658274807723cc449900f0e0619bc38286ab05be212c10d88650602364414088c7009223b201cc8ef0a160ddc46388b91036147426782750faa137c193900b11d900c62d98232805f38ec6f681128057040c2198da48053112c00a40278c22022473c401b804e245c014890b0056086c49d882f0ea214bc00d878720e610f449581bb07fe24fc80787050d7a3a4c17089110f2a24e2015c91f05a620ba014c2e5105d009e49e82e9105d006e23d8cda801b020c417400780aa016c1e7846e800b09ec001c00518d6003400180f300350016002800d01e6000c4134005800a31c40038c2900563fac5ef836b00522db40678027000612d4079802f1756010404280d9074a31dc6308073181603942118f8b0c9600fc0358070805f00bc0398c0a805f00a45b68075000a31c40038c2900563fac5ef80cf001a000c25a80f301ca00bc018841b023e22743238dbd05be0252018c36b007100be0148b6d00ea00146388007185200ac7f58bdf08ca0ed4067800d01e62bd457883e5080200bc77284bb062a316c31d8529070218cc05680ab08fe33fc8ab402b800e04aa014c00d000e30a40798003205e31ac00dc1f5105d00360038c29000a31c402e8172800f001463881470096001c6f880871d820c1400b8ec4800f00a41f28c4d001a302c074803b000a31c40a280070056000c25a80f30ba631e4099801b0c36106c08f864b00be30dc1028867030e2eaa00dc007189a001463885d318f203cc1b5836706c231ac62d8c61000620bc33c883517560ad41de8fd9006218da006c00518e2000c0284007801a2db403b8147000a31c4079807318163134003834706d60d846358c610312403431486331fa6006c5d54007800a31c401483e5000e186a039c00518e2000c6268051827e172c153400d809600a41f2800518e203cc0018c4d001a11f46898308800f03a400184b501e6106c003811e809700a400180f318ea05cc4178467104d00ae0028c7101a6033c6358b6d06d63db2014c00301e600a40b9882f005212b463a4029800a31c401480f30006101421e81a51055001e00386468053051c0438bdf01ce0eac31d864f005201dc03d84b6805303cc0a5401b989a314c0bf85d318f1003611f8402800f36f431380cf02cd00160018c77000a106c20f8c0b20b62f7c0b5800318ee126c1eb400598ee126c0798003105e03cc63b849b000624d421f8005181611845ef80870ada19e48178bab001a31aa002c0031cda17d2001c003175600a463587af000e31c40028c0b18ee107c24d801b16da033c0bc8c61086e0d3407f804a8053001c6388005181605e40148c2900a231da014c00718e20d5c251801b16da033c0028c0b02f231dc20f80290095006e00184b0800f006c64b8003175600ac003401b80062eac015801b18d6001e003806b828a313200dc0031756006c0c88c52803731dc0028c0b00362f7c07280d302f230a40438ab1096636fc1f28c6108360d8401cc61b1899006e63b803918523fac00d403982860014605813102f200e45b683b10c56106c1c287b518b500e60028c0b00062eac01580d510ce1b1c1b38c6118b6108c7f8831908ed00160018bab0326314a001c005185201ac63b8005185201cc00d8feb17be00e4065802b02f231340a280030b96174c2e08c79098e31848148c5b06aa04bc0fc81f7186e310c0d7900708ae090a001c34706c2000c630407398ee31c409c80390936112432d86a7012e0d5c0394097807231c409c849b0892196c35386591b7a195c31980051852006c23280cb02f22bd45788c6b205e2db403a8097012a1ec47fc85290422151c368835300e7111c20d808280730014614803900d7302c0c78c5280bb3fac2fa4039800a30a4014c1170bea31dc0b98feb18e2126c23080fe800b029c0a38195000a3ed40b08005028e032c41d83e518ee03ac09d8179080a10346388c5b0252126c1a9841b088500160a38bdf010e039c002855718ed00160028c0b17be04d40a3808700d500165ef80e7026a00a40a3808700e601ec065803902f2029432b865d0c66191432780ad08ee01740a485470b520a1400282150ce102965ef80e7026a051c043807b019605e40d580a50ca6052a002c41b072207840f18da1000a0d1c1948303067a3182052cbdf026a051c043863f0c920eac84a847707ca1104149841b18e231340a2847108a501ce0398147014e0652039c72f0c66195c0398c77189a03bc0528c710272126c0b08448814b03ac20580f70b3a089a039c147010e)) (q (ReplayFast.packedGroup 6 0x15e002876280ab00143ad4023800a008a023c80318c5010e4018c66808300f464f84a3193900f624d8c9a8027164419f4011800a35dc73f833b04ca07a42e6843507be1d72003c2bd0c2201dc003400f845a11f2003c2e905a6275a002c857000e001402c81a50009001e05580470086001c21b8005001e00440d087e28023123424187d2801f015402d83cd000a011c0218007086e06843f187d3000e011c0208043177e12ac21086871769001e0558179008601041cb88570022003c0ad805700b6114c00387550052004c40587e70efe00f43eb400780b601541e4800f000a02840bc8011000e3b04083809f01521f2a06cc1c51a5902a624484910fa5027e3e0800480b303fc00d40518a6e0772022cd030bf5004e1798012807b02a402380410f31004e20e829d0535001606c8741000a218c39e80050e3e039406c874100ae0154023805900b618443a28733201e1c0c33780130e3200f46f38e310e720a0438b81a3059e1c341788722807b14bc02a8059007a0bec13d8d6c807b085c120824704c2036a009c013000a03643a080570022014c8aa810e8027001438f80d90e82015c023804500b20aec18d91290b761d142e7873d0e66329c26d900f0e6a1ce438284e10d563c4c393400581b21d0402a800f00260164389809f000a344c0eb827d05d5001638f80050e8a168c02a800f013e1c4c06c8741008e011402080590e7a09f4807851f0a6e0b7c38283fd0e361aac26f82d10ab204dc07385d10b76136c02887330e72069c25184e518be2e9c01e8b6881cf164406c874100ae0044009805900a6023c08781d71ea214ac20684c0800b03643a085ab0c220012072c0e50022003c020804320da0f0438640e581ca057c38640e580ae0104021805901ca0aec5c640e581b201443a040d981b2039438685e70082010c309832c81cb0104021819505aa055439140d981ca015402c80d904f6010402180e705ea0872073c0410086206451c870c81b30114020855104e200440078041008603640ad83970e190016008800f0082010c0028717032e18240ad817d0e19039616a8722800b015402c824b000903660208043113100c679a8e1900620bf206bc695097a09d206ac5b30896163c11683b31019034e29c9136819f3bec72c8411086a166419840cb8b4e1f4205fc0f90aca056a059c5b1036902be06b8c6d092e31ba052cccf07510226788807780ee022415e8e871401022603b82bd05aa244a03bc08905aa01da044c0770a9e029c04480a50a76085416980af050a262c47f88e720ee16a40ef8670815f02bc03b40a582d20bdc04480a700ee153c059807d014a267c6538e4f09e2333c1bb8408816705a417b804e811301dc04480af85a6226a044c0af0a9e16ac7d980a700ee179415e828505a6076446d886d11ce129c28c8585012a0f4410a85a9011223fa057c54f0b563ecc03b82d310da226c47c82150a32378447f84f90cea1e846a540ad8b221dbc11340ab87f61d9a053c54f02423672052c2d112a101ee19d8e3080ef01dc0d2807a812f169c37981e51aaa13dc0ce407b857a01ec4574095a0861adc38e408989f2188203dc2bd01fa16ac044807b010f04dc11b407b811201dc03d851b0b5605a417b82bd0a9e013c04a88a3191e1be43558086812b164468385ab0b9a17441d68097012a007c00b80f10221025e2c082dd194e0b9c4ad40959a0e173473f8093075a174429d85910a3616ac17b854f0bd2358437c84e10cd61aac85f83b504aa0ebc05381930172093c37f876f0fd6072c047408980ee146c2d5816905ee0af42a780150102228c64786f90d56013c043c5910a36410485f84df076a23dc2ed82b910063bbc4848f46810304dc116407b857a1194765846880ef341c090808280eb08940dc40738f9e01c40cd88ae80e3066c17182d510e501ae29c837307720e8202fc4910a8602a4249405d886e159c1e991271c5501460d1819f0071012e88e86ab007f42fc0274035810200d201dc03b007d00e601d8039225211aa01dc03b0106014443e80d10095014601c886321d9012e01d800d11be00e40258ddf11e6123c6cf8892809700ec04180390096442c73d8dfd0601012e01c886321dd012613b80028077162c01c83db0b5e3a1401d403f8072229c1688863109500ee425846b05be099c43e40398c2223cc01c80830076013c477873305b6229c45c8049112500ee01c80830e661e0401f88c711de1844479803b11da167c29e88a70b16356438282d110964264232841911d622e440d8684807f00e40418733007e229c168884b0a5e048a01fc0bd05e209bc79e80bf066e1d7201dc54d0072020c2da87330f0220b4453858b013610e4168884b0a5e085c73c825906fa3e5c1d38ee280731844479801b11de22e429b803f11be123c8c987050e0e1a5c35586550072012c453803b00a2224c723811b028e062c053805d11da16b418b854d03b6212c4638be70641017602588a700a2088430888f3003600fc46f848f11de14dc8c987050d2e1aac01c88b9055e447414b884b0a563c6c47540518036184447988ef0a6e00fc46f91930e0619bc028887d1d12224a028c8ef1172147400d861111e614dc01f88df23261c14355886520f2137c6c888c70096229c01d8d870e6601442d6854b20ea402c1168267053e) (ReplayFast.packedGroup 6 0x93430e4101862611ec46e40f58dea013a071c20101c617bc295852f0a02179c03d83730a7228d428e83c502ce2ccc59780f51b22000c36b8bdd0d9a08ac5bb40f590aa121429c885500721c1434b86ab073e44d419384df20160732071c07b146a0f1407185e702ce103c29785050a0214740d1808d19ae03fc07980270b9a174423f8c7b1892034c13b825b0daa41d466e8691052a1ba448040e38bce059c1e286ae80f701ec46680df119e1844071824b02f9038e03d88cd01be233c3088e0707d1037e51a851d0a6e3aec01c407b80f6233c2f38a35078a231c06f88c50902184c66140df8bce037c23e844b07f2203407a820b0202016e0aa805a81bf0f14463846d00f6233c51a8cbf090212244628d39209e0f6c04685af02aa054c45080ad05b221da05ec58f00520fe42168e2b0cbe00c41b4829913bd01ee4638169057a040201cd00f0a6e01ec44486011aae149416a82cf113621c401c8485017a223203dd00f01be01ec071804e80f7403c06f8537020a04ac446807b1cfe0cec44a84df085a222c34f888e825739f480784851125038e6ac859f112e03f40468e511282223206fc5370a4a355a05ec9410a6e0412035c2e7017a04bc03586d519ba04ca035c0bd0256023404180bd025e239c07184df0a3e01ac09f80d3009e1494448866b118a037c36081df02c904be05e812b001a147c2d0848100a202f4095800d077a02341688103113d04ae05e812b025e0b9c473412f85ce14dc8c9817f05a2046c16f87070caa1c0c350866f0a3e16842478051025605e407184df0bf2221445781371c8e051c15986cb03be158c2148725025e0ac4466417f8256061a097c2b305ce132c47f40bd817a02341738de50257068c01d40bd82fe038c26f80bd1cfe0b4445082df025e21da05ec0bd05a2024c16f812f110102f60c487050d561b1416880e309c214dc6d183b50cd605fc0c582df1cce013c05e80fd114102f605e81bf0f7a0c9c26881df07e222a4439812b026e0b2a0c5c1890e0a1aac168859f01c6138425484c90a6e368c1da817f09be147c446818b009e33841b882d10dfa22220c5c0bd111222543de879b07e1062629b80e309be05fc80781051cfe22320bfc17f009e062411482770a6e178c01d818b0e0a403c0c3418b8422147c33586ab04a6368c1c9839915da33fa0c4c51f090a034c6ae8e7c82ff05fc0468e510e0a1aac28f80d31b2200ec17388c0830f0b9c44d417f81fa05fc168888882ff147c29b85fd0e0a1aac06982d1114d038e28f83e705a21b5466e900f01c605fc728808d030e03f444441879aca22420bfc0e30a3e0f9c36a8cdd201e0ff467b8d790b420b9c0b384890266023444680ef112d059e01d88f081c7147c1f381670daa33740278f6b1ab6077c33385370422094c73e85e30ac23c5c1cd900f01c604120b3c6d519ba013c7b585a10265038e6bb888c804f038c0b388e9114a18440be855105a2009c424417d87fe01220b9c3e30045059e0b388e480d701ac09f404d9b0e01320b3c53711be04fc355816682df04cc38286ab0a6e059e7928416827f1c14099d00f112101ae20b86ab0a6e0ef46d188490a5e085c035854d052e231424285ad03b501ae424852f0d563c4c26f83bd0a3a1a5c346824b02d205e429b88e322de23842c98f4b199e0f2c462848506e601ac0c6838c824b0ef428e8537019f1b542ac405d82d223942d580790c22239c16a82e3114a21ec099827880630f4c02e8f49019d00460088031024a16ac7d981a3124904963088e068177339467985ed0bde0d42043c873114a021c45140319c0e004430889f2802305bc0b389e3218a27c400889d105ce257c018844f088a2032018c5271a3211cc6b186f913da1a34355858d05da133c18784b88023381c0b7816713c602ec2d989f10aa2183c4d690c50bce004404985350b4e00c421e8d190df21b141ed89ad0126169c092844d0b8a0a8423e914c824b16cc4f8853521760c9c80284cd09be138415689ec80630f4c406844b0b1e10b47368031064e396c2ed846509be18946ff40bb8b6643142a885830b02264c22782cb05160a244068125088a1f1409f80bb1e8d05be0b381a30b563ecc48e87ff0b220ba409b843882cf0ba43c98167114202240b4c1a30119059e3c985e70b5622b435888a3045a04dc0394159876e1ba468084a4829726140d2804e829303ec3cf413f8a9e015c056825506ea0f7419b89fc82771aac79141399892128c63e4135831a28b2099c50d0c0a34da098c74f087904be1438591087104ae1939005070e1b72094c4f303a23b5a091c3010591023600d80bf1072209c41a85371e4a1b5466e900f10450016827883b1b260f54113808d000902fe091883705ce101c016881d0f2a39041798831009e148441a80bf0252048c203883705ce20740168e41106a006c2c88e6b03aa424c1ea882a825320d403c801a824720d48b6801a817f1be4355831f217d001600280be815b00140564121800a10aa08fc0050745047600281c2822f00140914113800a1bfa088c00507e9040e00282da81ff00143ef40fd800a1e0207bc00509b903ce002815881df00141df404d800a0132075c0050fb903a6002878a81cf00142cd40e5800a1e1a06dc0050c4502ae002877681530014161409f800a1dba02dc0050ed1)))) (q (q (ReplayFast.packedGroup 6 0x29a05ec2c101c902ee6c48e4a814f06ec072815719fa11f4827845b004615ac2b881c70d7228ec1ed80a711a2239c47086f7082d029e0188103011a120c1ed847d209e0c8c046874b014e046c6108b5d179605dc60a40a7912a226c44786f7111501de79e904f004501c6076814d0ead012e0258883006201dc43c816907aa22140548f1f00e101de44280a900ee221c31c80bd10f5012e054837700ee221c43a8031110600e4035851d077a1c14025883c80ef220c04d807710f20f5405d8611110a163c2d583771eba0d0c0ea807080ef02ec01880a710f6184444188850d6221dc03b83948177220c683809a814f029c054c875000a220a053c875015202fc6f6854f0b66029c05d40bf89ce02a64a0888107b633946f68ffd0a9e16cc79d80a9207e07540ab85eb009e21c42be9067110a00c41938e011e5e032a05ec3e50d8502ce46080051205022e1f0830c806b022c01a40718bce01c201ec03d0105026e002887480af027c056823706da015a04bc1a30061023e145808e812b0dac229407b80f6060c0c283c280f71f3433c8b7080bf006c093801b00be00c433c815c80bf39b40b1405d82c205ac5e7403da18a00f401d82bd029500f601e803105d20b4c02e812113e100f6018807d007600f4174861100bb00c403e89f3219625e201ed0c51c761d940018093135a09dc04b809509be329c4f6403b85a600c6018803d007625e201ec16721aa00f447988ef0a6e224c2d18d570e02185c38286ab0d7a059c28d879511d615fc721805d11da45bc78783831171017614381670b5a08b480c403d912623bc01d81670b5600f417982f5009e02fc171887d0f2a39ac13388eb012a23b42a4805d00be13642e7911e80bf0a1c76f822d06fd01762d5826705e60c2c2c88e6b01f60a1c17a8f1d01b21cac0e38f071cda008c1a28239010a213201ec1671c824352018c79302cd003600d81a501190016002800d01be034c51a807b0a3a241c46e8d631a3203f423982e711f61be426f88550d1a446c2af402f84ce0bf2006c00501a601ec1b98539146a00bc018843f089600f402e88df001a122c6b287d500be1c144768257009d0176242846d008a156c6e7403d8bc20dcc29c851d11e6088c474847f02b2026c6e784a50f522404193855d0d66137c2d68e3509fe1aac07a4031805e0f142c7800501a601ec51a803111e60174243847f011a23a42d7880d0166036c01e405d81360c9c02e879711d102ce111851d110e3d241668921039e1be204dc3730a7214741cf8691019d017647983270656240402e86f9043e38c447d405d8b5a163c29c851d0d56155426f8170806301ec51a80310a3a122c2d08050806300c446f813319ba0492018c02f00f60dcc29c8a350a3a00c4232805d112602664c08705201d01762d78539090a017434b8219073d017637c870504061b3a018c3d50b5e335c0758030805f28d403d80d3000a0f144838613100a059a002c00501c600a42c785ab01a601ec29c8a350a3a01742ed802f0d261a4434586d50aaa0c8485f885307d2154404c88f909c223fc805809b066224847148299045902662c785db0abe329c187902308ca0fac0788e10805f0014071805d02ce16ac014858f0bb6034c03d8539146a00bc47f86e911ce0fe434d8299018500be2d5858f02ce176c1b98549201641d419381ff073e121c017880d0132023406d86d280bb147403d84df099e001407180290b1e16ac0698539146a01741e9880d02da0f140618e6d0382036c63d405d8daa1a4436c8d5509be239c37788ff005f1524473858f06e6059c23f83d5073e05a419387d90165001607180290b1e16ac03d8a350a3a0f1401780bd07aa001406a84df0b9e133c36b868b05da0c3c20a84d5020a017477c847f01ae108460d410591be00342468c8a81ab038c2d5858f00f600a405e80d3000a0f5406a81050dad0016232846d01060012082c6170d1604ac1768e43059a099c18782ad10fd03566c8807a817b01ec07180290b56034c1e980bd08ca035415e810502561b5c6c8412b8d16185c1768e43061e0ab40ec410580f6038c06a87d9009e0fe413f851d09be05b426780c30dae14fc09b86731cd100be2c785ab1156175471d8cc309be04141e981c1005d04161b9810508fe0172082c8df001a23b424681c881fb14740968d1881c7034c23e80d3146a038c46d83c502ce1cdc66080fd0ba2322207ec32f02cd038e03d8a3501c6234c0b482bd040d038e29c851d1a32260437c40d381a6162c07185f681a711942f3807b0a7228d40b380d3087e03f4252813b0d6503f606985e702ce0804071807b08fe121424388e9011a11ec2d782c5103e040c2e888b100a60b3c44340d38402179c0b383c500f6034c23f8485090e23a404685af01f9040616788b081fb040c45882cf110e036c02040d38bce059c100846501c601ec1b98539146a147408280d300d600e40d187050d1a1a5c09a838e81a7179c0b3851d01fa1a3c36f80d281fb119428e902301fa040447d40fd8a3a1194811830f06e60e3c02785e702ce14e470484fd09be24040d191450f66023436a88e90d2228b40c6821301fa22c2082c2010bce059c1e2846501c601ec1b98539146a14741258d910dae1b543458cdd0d22408c01c8a2d061e040447d90c109fa07b45428c471656) (q (ReplayFast.packedGroup 6 0x10400f89d48083000401d82d3119500ee01d805500a500ee01d802b005e162c2fc809700020eec020805500d6227c84c84ed08ca25340984055834a00ba020c1a5000900ee015802f0bf2000402a82d300d600ec02084ef059e1194775809a80770004169802b0bf201ac8aa803a80ab0b4c029c00101a622ca020c1a5026100ee04b800100fa00d616780a8805f00d401d89c7000227441b9802b0a8600c44d6882d13e2202421e900f08ea1c141c5868d0a4627b2015c097005600f40158035005e27d201ac09700621254041402f807600ae0d282010002230c0028904803f040c04b401788aa03aa000c03502020e54079847b00023ed401a8377002e42ac00f8ed101da01b403287c50fe600ac607815b06820214061402b81e600d40008017003e11ec83e83771da21ab40328ecd005e1f143f9900500da03b422b8287020a1b847f0802100561c841b78e08805f14bc05f8070803f03cc23d80011f6a005c85580351e220ddc00f911d02460bfc02f8091006a3c44079847b011a0b4c4918927123604ec48c401f81e6007c000847b087609aa00fc01701e611ec000801f021e1f1401a83770d5a3c4475082fd0272017a00fc0f3006a005c23d80011e22007c00e83e30516023c0848ea105fa017c01585ef06de00bc0948e0906ca0c74034827d027100be079847b1296031c0378067079e04e2015cd130bb9005e00080f308f63b0418884d7028608f404791291a2633943f780c6801b15cc2e08d2c8003162c017800d01e600d4788847b0002109422b8017044e0be43e440178b1616bc2dc85c10fde343c742827d189900062c58035001a00ac079847b0cf2005c67e80e502ae3af405180a106ba45d40df821b1a1e0904000842f0366044a00bc0f3006a19e42c5847b06ee04740208017025e3af42d783c6808304743cf8ce51a1e19441e3402f8202012c2c88053006a023400685d1056e17040159129005e01240f38040805f00d478880f3005e022c17e4041801a04040258053028a0adc2e085d12252207c2808041016209a405b81ef066a01ea020c10101e6012c2c8803500560234788847b08f202541ed8941005e384c090400d806a003402080351e220ddc02a805d013e447418087c880bb40bc08682fd00b90156031804100aa03cc2f78377207240bc7b98ebd0b0e3db4192911d19de382400c8f071dde035202ac041006a3c441bb80a7223a01541f68514814f010404fcda70c81018e1c4804080ab0bfc3e4404180aa339407980351e2211ec1bb858b0b5e10e40978e03200a018c3cf82fd00821f240184055806a3c4408080550cf2029c3e085130036027c4d4848f1345027e07980350cf210940428457019e15cc04f8d1b2252412407a40a78b16015407980351e2204041bb804b011a00c402980d1035216ec0978091010a04140ad409181ca0bf40b1405582f60152045c45701c9015601a8f110602024402a80690116029a048c0351e220c0404880a7808200c2048c05d22ea1f2202ac0351e220c0402a807b01170fdc02e407b8202012c07b805280ab162c01a806501c20a9c048804100f6006a01acf1102020ddc0658103015603640418117011602d40328069020203cc06580ab01b2040c2c88f1108f60ddc781819905f60f2c2a980a70bde02e41bd80351da20152053c81f014e134c69040b981e611ec78881030116019405a8101019602ac06c819905f60f2c802855306ee44740348f0301ba020c2f7837b006a03f414b8055041e051c22b809f01722d3c02940b984fe173c7048641004e07c409b82bf0cea19dc3558709136221544808f1b11f5027e1b18d2c811703cc08080cb0156036404181031e2211ec1bb8125079e1f144be835f0796022c17d8133033217bc12e80b9013e044400e81b101c5049608080cb0156036404181031e220ddc08bcd8d05f6010206cc5af024d02ae081810101e6032c788847b06ee049406c85d1062202ac02981171d9a19446c6812c822f040407980cb024a036405581530ba211ec1888053051617bc0818f11016a343c0958117205e04b2092c10101e6032c23d8377103e14043a9813f0ca21f145f98d0f09d2049209fc377103e14043a980f30202032c894878902063c4423d8d8d0f7a0bec05a80f7027e16f416287c900a504fe3b085d71fd633ba099cca10936328a079c097026604040658cf10af233cc2cb80d901e504ee37381a312390406170800d02020a4c03e8103026b0b3c456410186ee025c080911d054a3a92080cf110526025c03e804f0206040429d803100721c143558f25059e227a099c611048904c646c8005026101ae00288c300d6210a04bc0df001b025c006412f803a005c07d8054818b07ac062884c825b0bec3e4412b8b221afc14484f4818f075c1a480c6824f380c092c33707b633940a980ac802300440a5412184ee213208dc32f0035041622b826681b316e42e880d881fb152c1bb837b079600d419c811081a7034c46540f582ea41842b640f18d3a00c2071c10f1a35037e0cf800c81af0ed424e800881ab3d9c81640cf84ce047405640cb80fa012a061c54b1e8d029e2808262800714540538613000502fe05385150c263132053c5ab014d00de5f88c1b197600dc65740bb8d022e040c187e4814f28f411f8f291482145405d80bd045a) (ReplayFast.packedGroup 5 0x4bc050804d027a018c1f28ca7000210541988243006e00ac231800722ea1e7c01d803c800f0074005823f0f824594303800700b205ac05d4007890611fc003802c805700ac01340378c5a002c139402b8062308c078805308fe00da00ec2e905a601ea000c5790001003e15c800f0476413c01580e7003a0a9c1be8cfd1d5a117c02b8027010a00c4046858909061f940c0809507de0b5403a404d850e0132050c02305720f64087401b804616ec00d83d504ce011a00dc06300460adc15c85bb0b8e174404580a1054e08ec00d80471b1628ec13b80af0061006e045915d1d2e028c07d906f0f3e0cbc1bc8d8b0036031426140a388be0e5c28b811a81430af4023401d82e602b200cc019003a06f2007c22d0532104a000c001001d027e00080b28137000416b402d800200b204cc001142502560008468812300048c3408f80023792045c0010c2501ee00089e880ef000445740758002236a039c001118101c6000890280df0004483406d800227ca035c001129101a60008a4280cf00045004063800211f202fc0011411017600089cc80b7000489c40578546052451d4023800201cc07280010046184c1638057040a115c1b18d8b036638cc3db8ecd0521008e2e38dab0b7603ec67e80771b56015c23882c70b8e17442dd80fb19fa173c05e836305560f8401181af1dce016c00080ff1b5638741808533079a0cbc4d3405b80020bcc30940578b76171c163805b1b5603ec02e805f017a07f402b836280bf33f403b405d8002016c6d58d23058e3b3411f80c880b7039400082c70c260af42388cfd0b76171c2e8845703aa386c7ae91651b160f3406085010f6e411c090803b0035015e2bc83e307c2361c03a802280ab00040394053916600144654049800203bc1048049013226f2024c00101de082475d8d78808f000412f4043850e010c8718ea080870a1c11685ad07f239ac021830101d1010e041896300020694027825105ce010c4248855109e11444224043882e259c4a7896b12ae1d344b640418002184c024403b8086126c02340359cd6054408f402f8042006402b402b85120db2000c055008200ec017802b02de00bc0158041012e00041e28a3500a60014242858b0872016c44f80350b2210e414480e708ca16bc64e8869087e036a020c02f034a025c08188ad008201742ca847b2132214202ec03b005e00ac02e84850a86361438287070d2e186447283db117e3c9c19385af11b244bc6ca8ce880bb000446540418452046201dc03b003e010402a885105a222b2020c055008200ec017802b00ba220c8aa88d90e9222fa02ec03b003e04d2020c03b0002))) (q (q (ReplayFast.packedGroup 4 0x8c17880468047010400fc04700370af404b4017800a005c00d806b003e0af4034401f802e006c035801f00fa01c200fc1550bf245a485080408037067c038401780ce0b4c038401182be0002004c00901ae126c5f6400f8116330a005c0350b5e00ba003c155012d001600f82e9000300140458001011e022404f400580620004002807900e10016000803100de001403885370b4212042ff87050d563c94039400580620004037802700e200e438286ab011e01cc04f809b077a012401f400185aa00c445680011162001403b8007077a11b43a38010800b000445880770b06160402588a30b560202000c8ad0002001400340018016024c2cf853700ee146c00b83e5019a227c00d8027089616bc000808709be160c007401b80ee0ef428d848100a1002e00588a90a6e01dc06685ad09d6227c73f83bd08da009c24085a1008a10fc000400b80ee15fc00580931282009c012846d113d002e03b800b000d005e4518017004e01dc2c08095004a22b200bc1ad002e1bc466e806319e60bbc4504017914601dc68c8006801f2044700400b89c21f0c6af821e800f0174174889e8003176c2ea85bb0b8e008c2e8801b0116003c00b82b70002090c23180070d9201848b290970016353c81640078ba2008c04585bb0b9e171c00d800f002e) (ReplayFast.packedGroup 3 0x163c008802b08b22484001801f0031000e001823f147a01540e98272805745d4083896f1f5e2482013c58f082600a404585b680230084008808b003245d42fa402185461094031858f07aa18b43068011011605d200cc08b04d900560108018802739ac011401180360ed400880890a9e3d1c009837700aa018c02d859108b627942b8812e80270ddc2a780170112006c1ea896300aa27942c880f90026347c00a80a50215004600b8011077a0eec002805e8023005c00d803305aa0262000c017000a000400d806f00721c14355809700220bc4027853b013601cc2ac83bd006100460088096804b033c02a4023812e)) (q (ReplayFast.packedGroup 2 0x8c00585f08013025c0d2803c8007008400180631476418404b807d002a039a001c58f0042004400181071d9a4184032800d1242025c0a7809d085a020c0b58008801b0084008800307aa112c01480070042041c03f8055001a0094041800f0122120400e4003804240bc00180290031000e0108027205e) (ReplayFast.packedGroup 1 0x1002e000c00480050036002c0038097008601f2005c14120fa04540098e6480130024002c1a5000a0b4c036400981be01f4004808b18fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23784 : (runProg 6 (evenMask 217) (s23784,get4 s23784 0) p23784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s23784 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4676,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5582 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2173,(R Z7185 u111 111),Z2173,Z2173⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u65 Z207 65),(R Z4794 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z6114,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,(R Z7706 u28 28),Z2407,Z2407⟩,Z3641⟩,⟨⟨Z461,(R Z4897 u78 78),Z461,Z461⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6526 u28 28),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2737 117),Z3882⟩,⟨⟨(R u16 Z710 16),(R Z5196 u102 102),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,(R u57 Z2952 57),Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4735 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5754 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2198,(R Z7287 u111 111),Z2198,Z2198⟩,Z3352⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4815 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1330,Z6202,Z1330,Z1330⟩,⟨(R u16 Z2469 16),(R (R Z7790 u31 31) u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3719⟩,⟨⟨Z523,Z4974,Z523,Z523⟩,⟨Z1762,Z6646,Z1762,Z1762⟩,(R u53 Z2758 53),(R Z3994 u78 78)⟩,⟨⟨(R u16 Z762 16),(R Z5375 u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z2001,(R Z6931 u64 64),Z2001,Z2001⟩,(R u57 Z3011 57),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4754 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1124 u94 94),Z5868,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2243,(R Z7576 u24 24),Z2243,Z2243⟩,Z3417⟩,⟨⟨Z329,(R (R Z4847 u78 78) u102 102),Z329,Z329⟩,⟨Z1485,Z6350,Z1485,Z1485⟩,⟨Z2607,(R Z7839 u64 64),Z2607,Z2607⟩,Z3784⟩,⟨⟨(R u68 Z586 68),Z5042,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1815,(R Z6702 u111 111),Z1815,Z1815⟩,(R u53 Z2819 53),(R Z4044 u78 78)⟩,⟨⟨Z882,(R (R Z5505 u91 91) u120 120),Z882,Z882⟩,⟨Z2047,(R Z7030 u64 64),Z2047,Z2047⟩,(R u124 Z3088 124),(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4774 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1164,(R Z6018 u111 111),Z1164,Z1164⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7672 u24 24) u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3489⟩,⟨⟨(R Z384 u80 80),(R Z4870 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z6442,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,Z2667,Z3835⟩,⟨⟨(R u30 (R u16 Z655 16) 30),Z5110,(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,⟨(R u68 Z1853 68),Z6775,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2920 57),Z4134⟩,⟨⟨Z922,Z5550,Z922,Z922⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7120 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5661 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2177,(R (R Z7235 u24 24) u111 111),Z2177,Z2177⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z214 65),(R (R Z4799 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R Z6134 u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2411,(R Z7719 u28 28),Z2411,Z2411⟩,Z3651⟩,⟨⟨Z469,Z4907,Z469,Z469⟩,⟨(R u65 Z1694 65),(R Z6582 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2742 117),Z3886⟩,⟨⟨Z723,Z5230,Z723,Z723⟩,⟨Z1942,Z6904,Z1942,Z1942⟩,(R u57 Z2956 57),Z4274⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4740 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z5796 u112 112),Z1076,Z1076⟩,⟨Z2215,(R (R Z7342 u24 24) u64 64),Z2215,Z2215⟩,Z3372⟩,⟨⟨Z301,(R Z4820 u78 78),Z301,Z301⟩,⟨Z1338,Z6218,Z1338,Z1338⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7808,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3729⟩,⟨⟨(R Z543 u91 91),(R Z4991 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1770,(R Z6662 u111 111),Z1770,Z1770⟩,(R u53 Z2763 53),(R Z4008 u78 78)⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z5402 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R Z2024 u111 111),(R (R Z6979 u24 24) u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3015 57),(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4759 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1128 u94 94),Z5962,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2268 u60 60),(R (R Z7637 u24 24) u28 28),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3425⟩,⟨⟨(R u4 Z335 4),(R Z4853 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6374,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2613,(R (R Z7847 u64 64) u111 111),Z2613,Z2613⟩,Z3794⟩,⟨⟨Z620,(R Z5052 u120 120),Z620,Z620⟩,⟨(R u4 Z1822 4),(R Z6728 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2843 117),(R Z4076 u102 102)⟩,⟨⟨Z897,(R Z5527 u102 102),Z897,Z897⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7042 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R u124 Z3093 124),(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4779 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,Z6034,Z1177,Z1177⟩,⟨Z2360,(R Z7676 u24 24),Z2360,Z2360⟩,Z3539⟩,⟨⟨(R u1 Z398 1),(R Z4875 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z6470 u24 24),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R Z2690 u60 60),Z3854⟩,⟨⟨(R u16 Z663 16),(R (R Z5131 u102 102) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u68 Z1860 68),(R Z6824 u24 24),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2932 121),(R Z4162 u112 112)⟩,⟨⟨Z956,Z5557,Z956,Z956⟩,⟨Z2143,(R Z7126 u28 28),Z2143,Z2143⟩,(R Z3179 u64 64),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R (R Z5688 u102 102) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2184,(R (R Z7262 u31 31) u111 111),Z2184,Z2184⟩,(R u124 Z3291 124)⟩,⟨⟨Z228,(R (R Z4804 u78 78) u91 91),Z228,Z228⟩,⟨(R Z1282 u91 91),Z6150,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2421,(R Z7723 u28 28),Z2421,Z2421⟩,Z3680⟩,⟨⟨Z490,(R Z4945 u112 112),Z490,Z490⟩,⟨Z1720,Z6610,Z1720,Z1720⟩,(R u117 Z2748 117),(R Z3978 u78 78)⟩,⟨⟨Z745,Z5302,Z745,Z745⟩,⟨Z1977,Z6912,Z1977,Z1977⟩,(R u124 (R u121 Z2976 121) 124),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4745 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z5842 u112 112),Z1103,Z1103⟩,⟨Z2224,(R Z7394 u64 64),Z2224,Z2224⟩,Z3380⟩,⟨⟨Z310,(R Z4825 u78 78),Z310,Z310⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6250 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7822 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3759⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5008 u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5426 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2028 u111 111),(R (R Z7006 u31 31) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3036 121),Z4388⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4764 u78 78) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5982 u24 24),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u124 Z2284 124),(R (R (R Z7657 u24 24) u31 31) u111 111),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3443⟩,⟨⟨(R u4 Z347 4),(R Z4859 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6398 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2639,Z3808⟩,⟨⟨Z639,Z5071,Z639,Z639⟩,⟨(R u4 Z1831 4),(R Z6739 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2847 117),(R Z4096 u112 112)⟩,⟨⟨Z905,(R Z5535 u112 112),Z905,Z905⟩,⟨(R u57 Z2086 57),Z7062,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 Z3097 124),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4784 u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,(R Z6054 u24 24),Z1181,Z1181⟩,⟨Z2364,(R (R Z7681 u24 24) u64 64),Z2364,Z2364⟩,Z3577⟩,⟨⟨(R u65 Z422 65),(R (R Z4887 u78 78) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1593,(R (R Z6489 u24 24) u64 64),Z1593,Z1593⟩,(R u124 Z2706 124),Z3873⟩,⟨⟨(R u16 Z667 16),(R Z5150 u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1871,(R (R Z6853 u31 31) u111 111),Z1871,Z1871⟩,(R u121 Z2937 121),(R Z4174 u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z5568 u112 112) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2151,(R Z7160 u111 111),Z2151,Z2151⟩,(R Z3205 u125 125),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z5723,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2188,Z7279,Z2188,Z2188⟩,Z3337⟩,⟨⟨Z251,(R (R (R Z4809 u78 78) u91 91) u120 120),Z251,Z251⟩,⟨Z1317,Z6170,Z1317,Z1317⟩,⟨Z2459,(R (R Z7779 u31 31) u111 111),Z2459,Z2459⟩,Z3686⟩,⟨⟨Z503,(R Z4967 u102 102),Z503,Z503⟩,⟨Z1736,(R Z6626 u64 64),Z1736,Z1736⟩,(R u53 Z2754 53),(R Z3986 u78 78)⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5352 u102 102),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1986,(R Z6920 u24 24),Z1986,Z1986⟩,(R u121 Z2980 121),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4750 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R (R Z5849 u112 112) u120 120),Z1115,Z1115⟩,⟨(R Z2238 u111 111),(R Z7514 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3386⟩,⟨⟨Z322,(R (R (R Z4842 u78 78) u102 102) u112 112),Z322,Z322⟩,⟨(R u124 Z1436 124),Z6274,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2582,Z7833,Z2582,Z2582⟩,Z3776⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5036 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1803,Z6682,Z1803,Z1803⟩,(R u53 Z2809 53),(R Z4032 u78 78)⟩,⟨⟨Z859,(R (R (R Z5490 u91 91) u112 112) u120 120),Z859,Z859⟩,⟨Z2033,Z7023,Z2033,Z2033⟩,(R u124 Z3084 124),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4769 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,Z6002,Z1158,Z1158⟩,⟨(R u109 Z2330 109),(R Z7665 u24 24),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3470⟩,⟨⟨(R u68 Z367 68),(R (R Z4864 u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1507 30),Z6418,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2661,Z3828⟩,⟨⟨(R u109 Z645 109),(R (R Z5098 u91 91) u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u4 Z1837 4),(R Z6747 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R Z2883 u24 24) u64 64),Z4120⟩,⟨⟨Z914,Z5541,Z914,Z914⟩,⟨(R u121 Z2119 121),(R (R Z7107 u24 24) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u124 Z3101 124),Z4546⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4789 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6082,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2368,(R (R Z7687 u24 24) u64 64),Z2368,Z2368⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R Z4892 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6502 u28 28),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2728 53),Z3877⟩,⟨⟨Z705,(R Z5176 u112 112),Z705,Z705⟩,⟨(R u117 Z1913 117),(R Z6877 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2944 121),Z4198⟩,⟨⟨(R u4 Z986 4),Z5576,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2163,(R (R Z7171 u64 64) u111 111),Z2163,Z2163⟩,Z3211,(R Z4669 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4678 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z5583 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2174,(R Z7187 u64 64),Z2174,Z2174⟩,Z3244⟩,⟨⟨(R u65 Z208 65),(R (R Z4795 u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2408,(R Z7707 u28 28),Z2408,Z2408⟩,Z3644⟩,⟨⟨Z462,(R (R Z4899 u78 78) u120 120),Z462,Z462⟩,⟨Z1659,(R (R Z6530 u28 28) u64 64),Z1659,Z1659⟩,(R u117 Z2738 117),Z3883⟩,⟨⟨(R u16 Z712 16),(R Z5223 u102 102),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1935,Z6885,Z1935,Z1935⟩,(R u57 Z2953 57),Z4252⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4736 u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R Z5772 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2207,(R (R Z7291 u64 64) u111 111),Z2207,Z2207⟩,Z3353⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4816 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1335 u94 94),Z6206,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u16 Z2472 16),(R (R (R Z7795 u31 31) u64 64) u111 111),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3725⟩,⟨⟨Z532,(R Z4975 u120 120),Z532,Z532⟩,⟨(R Z1763 u102 102),(R Z6650 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2759 53),(R Z3996 u78 78)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z5383 u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z2007,(R (R Z6973 u24 24) u31 31),Z2007,Z2007⟩,(R u57 Z3012 57),(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4756 u78 78) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z5871 u120 120),Z1125,Z1125⟩,⟨Z2264,(R (R Z7577 u24 24) u64 64),Z2264,Z2264⟩,Z3420⟩,⟨⟨Z330,(R (R Z4848 u78 78) u102 102),Z330,Z330⟩,⟨Z1487,(R Z6354 u24 24),Z1487,Z1487⟩,⟨Z2608,(R (R Z7841 u64 64) u111 111),Z2608,Z2608⟩,Z3787⟩,⟨⟨(R u68 Z587 68),(R Z5043 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1816,(R (R Z6706 u64 64) u111 111),Z1816,Z1816⟩,(R u53 Z2820 53),(R Z4046 u78 78)⟩,⟨⟨Z885,(R Z5508 u91 91),Z885,Z885⟩,⟨Z2050,(R Z7031 u111 111),Z2050,Z2050⟩,(R u124 Z3089 124),(R Z4474 u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4775 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z6022,Z1165,Z1165⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7673 u24 24),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3491⟩,⟨⟨Z387,(R Z4871 u78 78),Z387,Z387⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z6446 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2672,Z3837⟩,⟨⟨(R u16 Z656 16),(R Z5111 u120 120),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u68 Z1854 68),(R Z6778 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2928 57),(R Z4142 u102 102)⟩,⟨⟨Z928,(R Z5552 u112 112),Z928,Z928⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7122 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4696 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5665 u102 102) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2178,(R (R Z7237 u24 24) u64 64),Z2178,Z2178⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),Z6138,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2418,(R (R Z7720 u28 28) u111 111),Z2418,Z2418⟩,Z3672⟩,⟨⟨Z476,(R Z4914 u112 112),Z476,Z476⟩,⟨(R u65 Z1700 65),(R Z6594 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2744 117),(R Z3974 u78 78)⟩,⟨⟨(R Z731 u31 31),(R Z5231 u120 120),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1945,(R Z6905 u24 24),Z1945,Z1945⟩,(R u124 (R u121 Z2973 121) 124),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4741 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1084 30),(R (R Z5798 u112 112) u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2217,(R (R Z7367 u31 31) u111 111),Z2217,Z2217⟩,Z3373⟩,⟨⟨Z302,(R Z4821 u78 78),Z302,Z302⟩,⟨(R Z1339 u94 94),(R Z6222 u111 111),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7812 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3732⟩,⟨⟨(R Z544 u91 91),(R (R Z4995 u102 102) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1782,(R Z6663 u111 111),Z1782,Z1782⟩,(R u117 Z2784 117),(R Z4010 u78 78)⟩,⟨⟨(R u16 Z780 16),Z5417,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z2025 u111 111),(R (R Z6981 u24 24) u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 (R u121 Z3026 121) 124),(R Z4376 u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4761 u78 78) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨(R u124 Z2271 124),(R (R Z7641 u24 24) u28 28),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3427⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4855 u78 78) u120 120),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6378,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2623,(R (R Z7850 u64 64) u111 111),Z2623,Z2623⟩,Z3801⟩,⟨⟨(R Z621 u45 45),(R Z5053 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u4 Z1825 4),Z6732,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2844 117),Z4080⟩,⟨⟨Z899,(R (R Z5528 u102 102) u120 120),Z899,Z899⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7050 u111 111),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R u124 Z3094 124),(R Z4506 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4780 u78 78) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,Z6038,Z1178,Z1178⟩,⟨Z2361,(R (R Z7677 u24 24) u64 64),Z2361,Z2361⟩,Z3540⟩,⟨⟨(R u65 Z415 65),(R (R Z4883 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1517 30),(R Z6474 u24 24),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u124 Z2694 124),Z3861⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R Z5133 u102 102),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨(R u68 Z1862 68),(R Z6825 u24 24),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2933 121),(R Z4164 u112 112)⟩,⟨⟨(R Z964 u91 91),Z5558,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2145,(R Z7151 u64 64),Z2145,Z2145⟩,Z3195,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4714 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R (R Z5691 u102 102) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2185,(R (R Z7264 u31 31) u64 64),Z2185,Z2185⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z248,(R (R (R Z4806 u78 78) u91 91) u112 112),Z248,Z248⟩,⟨Z1288,Z6154,Z1288,Z1288⟩,⟨(R Z2423 u45 45),(R Z7728 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3682⟩,⟨⟨(R Z491 u78 78),(R Z4948 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1729,Z6614,Z1729,Z1729⟩,(R u117 Z2751 117),(R Z3980 u78 78)⟩,⟨⟨Z748,(R Z5333 u112 112),Z748,Z748⟩,⟨Z1981,Z6913,Z1981,Z1981⟩,(R u121 Z2977 121),Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4746 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R (R Z5843 u112 112) u120 120),Z1105,Z1105⟩,⟨Z2225,(R (R Z7396 u64 64) u111 111),Z2225,Z2225⟩,Z3382⟩,⟨⟨Z315,(R (R Z4838 u78 78) u102 102),Z315,Z315⟩,⟨(R (R Z1366 u28 28) u31 31),Z6262,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2560,(R Z7824 u111 111),Z2560,Z2560⟩,Z3761⟩,⟨⟨(R u4 Z555 4),(R Z5014 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1790,(R Z6671 u64 64),Z1790,Z1790⟩,Z2806,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z5427 u91 91) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2029 u111 111),(R (R Z7008 u31 31) u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3037 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4766 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5986 u28 28),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2290 u112 112),(R (R (R Z7659 u24 24) u31 31) u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3445⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4861 u78 78) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z6402 u24 24),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,Z2649,Z3823⟩,⟨⟨(R u109 Z640 109),Z5074,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u4 Z1833 4),Z6742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2848 117),(R Z4106 u120 120)⟩,⟨⟨Z908,Z5537,Z908,Z908⟩,⟨(R u121 Z2112 121),Z7064,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 Z3098 124),(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4785 u78 78),Z175,Z175⟩,⟨Z1211,Z6070,Z1211,Z1211⟩,⟨Z2365,(R (R Z7682 u24 24) u111 111),Z2365,Z2365⟩,Z3591⟩,⟨⟨(R u65 Z424 65),(R (R Z4888 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1594,(R (R Z6490 u24 24) u64 64),Z1594,Z1594⟩,(R u124 Z2707 124),Z3874⟩,⟨⟨(R u30 (R u16 Z668 16) 30),Z5156,(R u30 (R u16 Z668 16) 30),(R u30 (R u16 Z668 16) 30)⟩,⟨(R u53 Z1874 53),(R Z6860 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2938 121),Z4182⟩,⟨⟨Z970,(R Z5570 u112 112),Z970,Z970⟩,⟨Z2154,(R Z7162 u64 64),Z2154,Z2154⟩,(R (R Z3206 u94 94) u125 125),(R (R Z4658 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z5734 u112 112) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2189,(R Z7280 u111 111),Z2189,Z2189⟩,Z3339⟩,⟨⟨Z254,(R (R Z4811 u78 78) u91 91),Z254,Z254⟩,⟨Z1322,Z6182,Z1322,Z1322⟩,⟨(R u16 Z2461 16),(R Z7782 u31 31),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3710⟩,⟨⟨Z512,Z4969,Z512,Z512⟩,⟨Z1746,Z6630,Z1746,Z1746⟩,(R u53 Z2755 53),(R Z3988 u78 78)⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z5356 u102 102) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1992,(R Z6923 u31 31),Z1992,Z1992⟩,(R u121 Z2981 121),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4751 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5852 u112 112),Z1118,Z1118⟩,⟨(R Z2240 u111 111),(R Z7516 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3412⟩,⟨⟨Z323,(R (R Z4843 u78 78) u102 102),Z323,Z323⟩,⟨(R (R Z1441 u91 91) u96 96),Z6278,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2583,(R Z7834 u111 111),Z2583,Z2583⟩,Z3778⟩,⟨⟨(R u68 Z574 68),(R (R Z5038 u112 112) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1808,(R Z6686 u64 64),Z1808,Z1808⟩,(R u53 Z2810 53),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z864,(R Z5498 u91 91),Z864,Z864⟩,⟨Z2038,(R Z7024 u111 111),Z2038,Z2038⟩,(R u124 Z3085 124),Z4414⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4770 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,Z6006,Z1160,Z1160⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z7666 u24 24) u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3471⟩,⟨⟨(R u68 Z372 68),(R Z4866 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1509 30),Z6422,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2663,Z3829⟩,⟨⟨(R Z646 u78 78),Z5105,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1838 4),(R Z6755 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2914 57),Z4122⟩,⟨⟨Z915,(R Z5544 u112 112),Z915,Z915⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7112 u24 24),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u124 Z3102 124),Z4552⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4790 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6090 u111 111),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u109 Z2380 109),(R (R Z7699 u28 28) u31 31),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R Z4893 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6506 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2729 53),Z3878⟩,⟨⟨(R u16 Z706 16),Z5182,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6878 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R (R u121 Z2945 121) u125 125),(R Z4206 u102 102)⟩,⟨⟨(R u68 Z999 68),(R Z5577 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2164,(R Z7176 u24 24),Z2164,Z2164⟩,(R Z3232 u64 64),(R Z4670 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5586,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2175,(R (R Z7229 u24 24) u31 31),Z2175,Z2175⟩,Z3246⟩,⟨⟨(R u65 Z212 65),(R Z4797 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R Z6122 u24 24),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,(R Z7708 u28 28),Z2409,Z2409⟩,Z3645⟩,⟨⟨Z464,(R (R Z4900 u78 78) u120 120),Z464,Z464⟩,⟨(R u1 Z1663 1),(R Z6570 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2740 117),Z3884⟩,⟨⟨(R u16 Z714 16),(R Z5228 u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1937,(R Z6898 u111 111),Z1937,Z1937⟩,(R u57 Z2954 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4737 u78 78),Z35,Z35⟩,⟨(R u117 Z1067 117),(R Z5773 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2210,(R Z7339 u24 24),Z2210,Z2210⟩,Z3355⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4817 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1336 u94 94),Z6210,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2475 u64 64),(R Z7805 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3726⟩,⟨⟨(R Z540 u91 91),Z4977,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1764 u102 102),Z6654,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u53 Z2760 53),(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z5399 u112 112) u120 120),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z2010,(R Z6976 u24 24),Z2010,Z2010⟩,(R u57 Z3013 57),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4757 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1126 u94 94),Z5954,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2266 u60 60),(R Z7599 u31 31),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3422⟩,⟨⟨Z333,(R Z4850 u78 78),Z333,Z333⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6358 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2610,(R Z7843 u111 111),Z2610,Z2610⟩,Z3789⟩,⟨⟨(R u68 Z592 68),Z5046,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1817,(R Z6710 u64 64),Z1817,Z1817⟩,(R u53 Z2821 53),(R Z4048 u78 78)⟩,⟨⟨Z887,(R Z5521 u102 102),Z887,Z887⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z7035 u64 64) u111 111),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,(R u124 Z3090 124),(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4777 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z6026 u64 64),Z1172,Z1172⟩,⟨Z2348,(R Z7674 u24 24),Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u1 Z389 1),(R (R Z4872 u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z6450 u24 24) u28 28),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,Z2673,Z3839⟩,⟨⟨(R u30 Z658 30),Z5113,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u68 Z1857 68),(R Z6821 u24 24),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2929 57),Z4150⟩,⟨⟨Z935,Z5554,Z935,Z935⟩,⟨Z2136,(R Z7123 u28 28),Z2136,Z2136⟩,(R u57 (R u53 Z3123 53) 57),(R Z4606 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z5673 u102 102) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2180,(R Z7242 u28 28),Z2180,Z2180⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u65 Z219 65),(R (R Z4802 u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z6142,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2419,(R Z7721 u28 28),Z2419,Z2419⟩,Z3675⟩,⟨⟨(R Z487 u78 78),Z4919,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1706,Z6602,Z1706,Z1706⟩,(R u117 Z2745 117),(R Z3976 u78 78)⟩,⟨⟨Z742,Z5234,Z742,Z742⟩,⟨Z1947,(R Z6906 u28 28),Z1947,Z1947⟩,(R u124 (R u121 Z2974 121) 124),Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4742 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1093 30),(R Z5800 u112 112),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2219,Z7384,Z2219,Z2219⟩,Z3375⟩,⟨⟨Z303,(R (R Z4822 u78 78) u120 120),Z303,Z303⟩,⟨(R Z1340 u94 94),Z6226,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7816 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3754⟩,⟨⟨(R Z545 u91 91),Z5003,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,(R u117 Z2786 117),(R Z4012 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5424 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2026,(R Z6986 u28 28),Z2026,Z2026⟩,(R u124 (R u121 Z3027 121) 124),Z4380⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4762 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1141,Z5974,Z1141,Z1141⟩,⟨(R u124 Z2276 124),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3430⟩,⟨⟨(R u4 Z341 4),(R Z4857 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1499 u125 125),Z6382,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2634,Z3803⟩,⟨⟨Z637,Z5056,Z637,Z637⟩,⟨(R u4 Z1827 4),(R Z6736 u24 24),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2845 117),Z4086⟩,⟨⟨Z901,(R Z5530 u102 102),Z901,Z901⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7056 u24 24),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u124 Z3095 124),(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4782 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,Z6046,Z1179,Z1179⟩,⟨Z2362,(R Z7678 u24 24),Z2362,Z2362⟩,Z3543⟩,⟨⟨(R u65 Z418 65),(R (R Z4884 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1519 30),(R (R Z6481 u24 24) u111 111),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u124 Z2700 124),Z3866⟩,⟨⟨(R u16 Z665 16),(R Z5137 u102 102),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u68 Z1863 68),(R (R Z6828 u24 24) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2934 121),Z4166⟩,⟨⟨Z966,(R Z5566 u112 112),Z966,Z966⟩,⟨Z2147,Z7158,Z2147,Z2147⟩,Z3196,(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4718 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z5718 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2186,(R Z7269 u111 111),Z2186,Z2186⟩,Z3323⟩,⟨⟨Z249,(R (R Z4807 u78 78) u91 91),Z249,Z249⟩,⟨(R u30 Z1305 30),Z6162,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2455,(R (R Z7729 u28 28) u64 64),Z2455,Z2455⟩,Z3683⟩,⟨⟨(R Z492 u78 78),Z4950,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1734,(R Z6618 u111 111),Z1734,Z1734⟩,(R (R u117 Z2752 117) u125 125),(R Z3982 u78 78)⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5335,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1982,(R Z6914 u111 111),Z1982,Z1982⟩,(R u121 Z2978 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4747 u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z5846 u112 112),Z1108,Z1108⟩,⟨(R Z2236 u111 111),(R (R Z7503 u24 24) u31 31),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3384⟩,⟨⟨Z316,(R (R Z4839 u78 78) u102 102),Z316,Z316⟩,⟨(R Z1367 u31 31),Z6266,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2576,(R Z7827 u111 111),Z2576,Z2576⟩,Z3762⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z5022 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1797,Z6674,Z1797,Z1797⟩,(R u53 Z2807 53),(R Z4028 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5453 u91 91) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R Z7019 u111 111),Z2030,Z2030⟩,(R u121 Z3039 121),Z4398⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4767 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5994 u31 31),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u109 Z2326 109),(R Z7661 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3465⟩,⟨⟨(R u68 Z361 68),(R Z4862 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z6406 u28 28),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2659,Z3826⟩,⟨⟨(R u109 Z641 109),Z5087,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u4 Z1834 4),Z6744,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2880 u64 64),(R Z4108 u120 120)⟩,⟨⟨Z911,(R Z5538 u120 120),Z911,Z911⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7067 u64 64),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u124 Z3099 124),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4787 u78 78) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1229 u96 96),Z6074,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2366,(R (R Z7684 u24 24) u64 64),Z2366,Z2366⟩,Z3594⟩,⟨⟨(R u65 Z427 65),(R Z4889 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1595,(R (R Z6491 u24 24) u64 64),Z1595,Z1595⟩,(R Z2715 u120 120),Z3875⟩,⟨⟨(R u30 Z669 30),(R Z5172 u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u117 Z1909 117),(R Z6871 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2942 121),Z4186⟩,⟨⟨(R u4 Z973 4),(R Z5571 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2157,(R Z7164 u111 111),Z2157,Z2157⟩,(R (R Z3207 u94 94) u125 125),(R (R Z4660 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4733 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R Z5736 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2194,(R Z7282 u64 64),Z2194,Z2194⟩,Z3341⟩,⟨⟨Z257,(R (R Z4812 u78 78) u91 91),Z257,Z257⟩,⟨Z1328,(R Z6190 u28 28),Z1328,Z1328⟩,⟨(R u16 Z2463 16),(R (R Z7784 u31 31) u111 111),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3712⟩,⟨⟨Z514,Z4970,Z514,Z514⟩,⟨(R Z1760 u102 102),Z6634,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2756 53),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R Z757 u111 111),(R Z5366 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1995,Z6928,Z1995,Z1995⟩,(R u121 Z2982 121),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4752 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,Z5856,Z1121,Z1121⟩,⟨(R Z2241 u111 111),(R (R Z7567 u24 24) u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3413⟩,⟨⟨Z327,(R (R Z4844 u78 78) u102 102),Z327,Z327⟩,⟨Z1447,Z6286,Z1447,Z1447⟩,⟨Z2585,(R Z7836 u64 64),Z2585,Z2585⟩,Z3780⟩,⟨⟨(R u68 Z580 68),(R Z5040 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1813,Z6694,Z1813,Z1813⟩,(R u53 Z2817 53),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z877,(R Z5501 u91 91),Z877,Z877⟩,⟨Z2044,(R Z7026 u64 64),Z2044,Z2044⟩,(R u124 Z3086 124),Z4416⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4772 u78 78) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z6010,Z1161,Z1161⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7667 u24 24),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3472⟩,⟨⟨(R u68 Z373 68),(R Z4867 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1510 30),Z6426,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2665,Z3830⟩,⟨⟨(R u16 Z653 16),Z5106,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u68 Z1848 68),(R Z6761 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2916 57),Z4126⟩,⟨⟨Z916,Z5545,Z916,Z916⟩,⟨(R u121 Z2123 121),(R Z7114 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3103 124),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4792 u78 78) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6094,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z7700 u28 28) u31 31),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3633⟩,⟨⟨Z436,(R (R Z4894 u78 78) u120 120),Z436,Z436⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6510 u28 28),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2735 53),Z3880⟩,⟨⟨(R u16 Z707 16),Z5186,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6880 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z2946,Z4218⟩,⟨⟨(R u68 Z1002 68),Z5579,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2166,(R Z7179 u31 31),Z2166,Z2166⟩,(R (R Z3233 u31 31) u64 64),(R Z4672 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5656 u102 102) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2176,(R Z7232 u24 24),Z2176,Z2176⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u65 Z213 65),(R Z4798 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z6126 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2410,(R Z7710 u28 28),Z2410,Z2410⟩,Z3647⟩,⟨⟨Z466,(R Z4903 u78 78),Z466,Z466⟩,⟨(R u65 Z1689 65),(R Z6578 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2741 117),Z3885⟩,⟨⟨Z716,Z5229,Z716,Z716⟩,⟨Z1939,Z6901,Z1939,Z1939⟩,(R u57 Z2955 57),(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4739 u78 78) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5788,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2212,(R (R Z7340 u24 24) u111 111),Z2212,Z2212⟩,Z3359⟩,⟨⟨Z281,(R (R Z4819 u78 78) u112 112),Z281,Z281⟩,⟨(R Z1337 u94 94),Z6214,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3727⟩,⟨⟨Z541,Z4978,Z541,Z541⟩,⟨Z1765,Z6658,Z1765,Z1765⟩,(R u53 Z2761 53),(R (R Z4004 u78 78) u102 102)⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z5401 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z2013,(R Z6977 u24 24),Z2013,Z2013⟩,(R u57 Z3014 57),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4758 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1127 u94 94),Z5958,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u60 60),(R Z7620 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3424⟩,⟨⟨Z334,(R (R Z4852 u78 78) u112 112),Z334,Z334⟩,⟨(R (R Z1496 u94 94) u125 125),Z6370,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2611,(R Z7845 u64 64),Z2611,Z2611⟩,Z3792⟩,⟨⟨Z599,(R Z5047 u120 120),Z599,Z599⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,(R u53 Z2822 53),(R Z4062 u91 91)⟩,⟨⟨Z895,(R (R Z5525 u102 102) u112 112),Z895,Z895⟩,⟨(R (R Z2078 u102 102) u112 112),Z7037,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u124 Z3091 124),(R (R Z4488 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4778 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,Z6030,Z1176,Z1176⟩,⟨Z2359,(R (R Z7675 u24 24) u111 111),Z2359,Z2359⟩,Z3536⟩,⟨⟨(R u1 Z392 1),(R Z4874 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z6462 u24 24),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2678,Z3840⟩,⟨⟨(R u30 Z660 30),(R Z5127 u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u68 Z1859 68),(R Z6823 u24 24),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2930 121),Z4154⟩,⟨⟨Z950,(R Z5555 u120 120),Z950,Z950⟩,⟨Z2141,(R Z7124 u28 28),Z2141,Z2141⟩,Z3158,(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5687 u102 102) u112 112),Z1023,Z1023⟩,⟨Z2183,(R (R Z7245 u28 28) u111 111),Z2183,Z2183⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z225,(R (R Z4803 u78 78) u91 91),Z225,Z225⟩,⟨(R u121 Z1280 121),Z6146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2420,(R (R Z7722 u28 28) u64 64),Z2420,Z2420⟩,Z3677⟩,⟨⟨(R Z488 u78 78),Z4938,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,(R u117 Z2747 117),(R Z3977 u78 78)⟩,⟨⟨Z743,(R (R Z5294 u112 112) u120 120),Z743,Z743⟩,⟨Z1948,(R Z6908 u31 31),Z1948,Z1948⟩,(R u124 (R u121 Z2975 121) 124),Z4292⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4744 u78 78) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1099 u24 24),(R Z5813 u120 120),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2223,(R Z7387 u64 64),Z2223,Z2223⟩,Z3376⟩,⟨⟨Z304,(R Z4824 u78 78),Z304,Z304⟩,⟨(R (R Z1363 u28 28) u31 31),Z6242,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7820 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3758⟩,⟨⟨(R u4 Z548 4),(R Z5005 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1788,(R Z6669 u64 64),Z1788,Z1788⟩,(R u117 Z2788 117),(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5425 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2027 u111 111),(R (R Z6989 u28 28) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 (R u121 Z3028 121) 124),Z4382⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4763 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5978,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u124 Z2282 124),(R (R Z7652 u24 24) u31 31),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3441⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4858 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6394,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2635,Z3806⟩,⟨⟨(R u109 Z638 109),(R Z5061 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u4 Z1828 4),(R Z6737 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2846 117),(R Z4094 u112 112)⟩,⟨⟨Z903,(R Z5531 u102 102),Z903,Z903⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7059 u31 31),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R u124 Z3096 124),Z4518⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4783 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,Z6050,Z1180,Z1180⟩,⟨Z2363,(R (R Z7679 u24 24) u111 111),Z2363,Z2363⟩,Z3575⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1520 30),(R Z6486 u24 24),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u124 Z2701 124),Z3868⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R Z5141 u112 112),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,⟨(R u68 Z1864 68),(R Z6833 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2936 121),Z4170⟩,⟨⟨(R Z967 u91 91),(R Z5567 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2149,Z7159,Z2149,Z2149⟩,Z3198,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4720 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z5721 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2187,(R Z7275 u111 111),Z2187,Z2187⟩,Z3331⟩,⟨⟨Z250,(R (R Z4808 u78 78) u91 91),Z250,Z250⟩,⟨Z1316,(R Z6166 u64 64),Z1316,Z1316⟩,⟨(R u16 Z2458 16),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3684⟩,⟨⟨Z493,(R (R Z4959 u91 91) u112 112),Z493,Z493⟩,⟨Z1735,Z6622,Z1735,Z1735⟩,Z2753,(R Z3984 u78 78)⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5338,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1984,(R Z6916 u64 64),Z1984,Z1984⟩,(R u121 Z2979 121),(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4749 u78 78),Z88,Z88⟩,⟨Z1114,(R (R Z5848 u112 112) u120 120),Z1114,Z1114⟩,⟨(R Z2237 u111 111),(R (R Z7511 u24 24) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3385⟩,⟨⟨Z317,(R (R Z4840 u78 78) u102 102),Z317,Z317⟩,⟨(R u124 Z1435 124),Z6270,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2581,(R (R Z7831 u64 64) u111 111),Z2581,Z2581⟩,Z3763⟩,⟨⟨(R u4 Z561 4),(R Z5025 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1802,(R Z6678 u111 111),Z1802,Z1802⟩,(R u53 Z2808 53),(R Z4030 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5476 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2032,(R Z7021 u64 64),Z2032,Z2032⟩,(R u124 Z3083 124),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4768 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,Z5998,Z1157,Z1157⟩,⟨(R u109 Z2328 109),(R Z7663 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3469⟩,⟨⟨(R u68 Z366 68),(R Z4863 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1505 30),(R Z6414 u31 31),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2660,Z3827⟩,⟨⟨(R u109 Z644 109),(R (R Z5090 u91 91) u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u4 Z1836 4),(R Z6745 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2881 u24 24) u64 64),Z4114⟩,⟨⟨Z913,Z5540,Z913,Z913⟩,⟨(R u121 Z2117 121),(R Z7084 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 Z3100 124),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4788 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6078,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2367,(R (R (R Z7686 u24 24) u64 64) u111 111),Z2367,Z2367⟩,Z3596⟩,⟨⟨(R u65 Z428 65),(R (R Z4890 u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1599,(R (R Z6498 u28 28) u31 31),Z1599,Z1599⟩,(R u53 Z2725 53),Z3876⟩,⟨⟨Z670,(R (R Z5174 u112 112) u120 120),Z670,Z670⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6873 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 Z2943 121),Z4190⟩,⟨⟨(R u4 Z980 4),Z5572,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2161,(R Z7169 u64 64),Z2161,Z2161⟩,(R (R Z3209 u94 94) u125 125),(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4734 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5749 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2196,(R Z7284 u111 111),Z2196,Z2196⟩,Z3351⟩,⟨⟨(R Z275 u78 78),(R (R Z4814 u78 78) u102 102),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1329,(R Z6198 u31 31),Z1329,Z1329⟩,⟨(R u16 Z2467 16),(R (R Z7788 u31 31) u111 111),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3713⟩,⟨⟨Z515,(R Z4972 u112 112),Z515,Z515⟩,⟨(R Z1761 u102 102),(R Z6642 u111 111),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2757 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z5369 u120 120),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1998,(R Z6929 u111 111),Z1998,Z1998⟩,(R u57 Z3010 57),(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4753 u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5864 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2242,(R (R Z7569 u24 24) u31 31),Z2242,Z2242⟩,Z3415⟩,⟨⟨Z328,(R (R (R Z4845 u78 78) u102 102) u120 120),Z328,Z328⟩,⟨(R Z1473 u31 31),(R Z6290 u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2599,(R Z7837 u111 111),Z2599,Z2599⟩,Z3782⟩,⟨⟨(R u68 Z581 68),(R Z5041 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1814,(R Z6698 u64 64),Z1814,Z1814⟩,(R u53 Z2818 53),(R Z4042 u78 78)⟩,⟨⟨Z879,(R Z5502 u91 91),Z879,Z879⟩,⟨Z2046,(R Z7028 u111 111),Z2046,Z2046⟩,(R u124 Z3087 124),Z4420⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4773 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,Z6014,Z1163,Z1163⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7668 u24 24),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3488⟩,⟨⟨(R u68 Z379 68),(R (R Z4869 u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6430,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2666,Z3831⟩,⟨⟨(R u16 Z654 16),(R Z5108 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u68 Z1851 68),(R Z6770 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2917 57),(R Z4130 u91 91)⟩,⟨⟨Z917,Z5546,Z917,Z917⟩,⟨(R u121 Z2125 121),(R (R Z7117 u24 24) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3104 124),Z4582⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4793 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z6106,Z1235,Z1235⟩,⟨Z2406,(R (R (R Z7704 u28 28) u31 31) u64 64),Z2406,Z2406⟩,Z3635⟩,⟨⟨Z440,(R Z4896 u78 78),Z440,Z440⟩,⟨(R Z1603 u96 96),(R Z6518 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2736 53),Z3881⟩,⟨⟨(R u16 Z709 16),(R Z5189 u120 120),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1928,(R (R Z6882 u64 64) u111 111),Z1928,Z1928⟩,(R u57 Z2951 57),(R Z4240 u120 120)⟩,⟨⟨(R u68 Z1004 68),Z5580,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2169,Z7184,Z2169,Z2169⟩,(R (R Z3234 u31 31) u64 64),Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23784 ok23784)
