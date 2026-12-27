import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s33024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178809) (lf 6789140497428692369440) (lf 286725)) (node (lf 125906229469349) (lf 810742496564248620) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650796044462) (lf 9150621008329054142554) (lf 139650796044462) (lf 139650796044462)) (node (lf 8121098343) (lf 7674737324360576057356) (lf 8121098343) (lf 8121098343))) (node (node (lf 1646737) (lf 3424613) (lf 6789194543922755797030) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 12080234548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022421578950361108) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 7674593210272011567118) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 1144009971319816199) (lf 972880879779774524) (lf 1204243)) (node (lf 132503030849705) (lf 125358016593996) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 1022439172210409508) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114357) (lf 7674584206371291693076) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797005) (lf 1026932871938015239) (lf 10805797005) (lf 10805797005)) (node (lf 1107989974287270054) (lf 8486484170782192386124) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 68725718605901) (lf 1022439175700070488) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980582641) (lf 7010555464011580047382) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1204359) (lf 3178821) (lf 6936804522011184791584) (lf 1204359)) (node (lf 11745419427) (lf 918828887218683948) (lf 11745419427) (lf 11745419427)) (node (lf 125907571876035) (lf 1022398488668962828) (lf 125907571876035) (lf 125907571876035)) (node (lf 892971) (lf 7231790287708884205582) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3408241) (lf 7010591507102250238000) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1116991671688085556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 7010609502809062080526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 12483354682) (lf 7674737355146901635140) (lf 1220629)) (node (lf 12148170915) (lf 14630469716) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 936845487771353136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 7674692292762348781588) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813711) (lf 139646433083399) (lf 2214813711) (lf 2214813711)) (node (lf 136901614280857) (lf 1135024762163740750) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070935) (lf 5903624713299868942348) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 7231979443291280621590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3490127) (lf 7305793446681575456800) (lf 1351813)) (node (lf 11342766245) (lf 98967723868206) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 1022439170599796748) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958059) (lf 7969669057857863204878) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 3441021) (lf 972874282710007856) (lf 13758734477)) (node (lf 105015240155307) (lf 12482887738) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 1022431474957811738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 891790797719519246) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 14362001413) (lf 999913472794525776) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 131956025983066) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 891816086956720188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8191291198819703324692) (lf 1007707) (lf 1007707))) (node (node (lf 6375530511) (lf 1080981567239487574) (lf 6375530511) (lf 6375530511)) (node (lf 105015911276699) (lf 1144052852273938510) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 6789122472035066576908) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 8191327228716233981974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3211609) (lf 792723700545093668) (lf 204817)) (node (lf 11611234443) (lf 8412634127599762243630) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 936826794463068174) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 6936696425724523053070) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731789) (lf 837764097616855084) (lf 7969930289725995352120) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 1026922976333381690) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 1022435873407041568) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 16643981317) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608357357961290) (lf 1130525565012131902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 6936696430122569564182) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 1144050653250650196) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099004218327990436) (lf 7010591487311040937996) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326247) (lf 828747000005984282) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3326265) (lf 738678305993293856) (lf 155659)) (node (lf 8412526037914533249156) (lf 8412553061706957799468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 9372081016405773746266) (lf 14161584323) (lf 14161584323)) (node (lf 7584129097) (lf 936825694481678348) (lf 7584129097) (lf 7584129097))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 8191147093527231856678) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1022431474555158548) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 7305703364793423233038) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 12080021511) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 797232803100295312) (lf 138552156323916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632900) (lf 1022425978204897318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982748852) (lf 8191102047635353419796) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12684845197) (lf 1117004866834595916) (lf 12684845197) (lf 12684845197)) (node (lf 1107989973884518550) (lf 8855473095452583051340) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1567320846287716428) (lf 5534662810227242549260) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 139654890193136) (lf 8191147084731138834454) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1335435) (lf 3293509) (lf 7674674284960909033504) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9371864818334892130348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1022407284762116108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 8191020979543525720078) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3391859) (lf 846773493143404592) (lf 1155085)) (node (lf 1433647) (lf 1026919677798547508) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1022439171270885398) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177937) (lf 8191201123528620867598) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981059645284720644) (lf 1144016568389681159) (lf 8191291225207982391364) (lf 10182981059645284720644)) (node (lf 1466515) (lf 16643981396) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1022420481854636088) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 7231979442191768993812) (lf 2023639) (lf 2023639))) (node (node (lf 4228128791) (lf 125353251864660) (lf 4228128791) (lf 4228128791)) (node (lf 33539064487963) (lf 1144034160575987790) (lf 33539064487963) (lf 33539064487963)) (node (lf 139652943790294) (lf 7231790286609372577804) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260685) (lf 8191210135125922136086) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3260753) (lf 7674737335355692335136) (lf 188423)) (node (lf 12416524453) (lf 112161863598126) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 720654012348891150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 6493947546356924235790) (lf 2056363) (lf 2056363))) (node (node (lf 5301739535) (lf 3359103) (lf 7674692312553558081592) (lf 5301739535)) (node (lf 105015240155279) (lf 125356808634426) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8191291195521168441358) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 14630469639) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 126459138850916) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691760790363645214744) (lf 972880880249536572) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056411) (lf 6493947550754970746902) (lf 2056411) (lf 2056411))) (node (node (lf 10551960982613844508686) (lf 1144031962157006934) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 9224218816401005428890) (lf 1080981565829988436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 8191075021639542636556) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 7010483408616565243930) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598041) (lf 3342681) (lf 7010609514903689986084) (lf 598041)) (node (lf 12550758563) (lf 1116988373153202222) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 137998239498254) (lf 14027399367) (lf 14027399367)) (node (lf 16175177901) (lf 7674566188674247294990) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 918828890909671468) (lf 8191327247407931654200) (lf 5436088337)) (node (lf 26941189365801) (lf 1144016568389894202) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1130525562998865952) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 8191048004439824875540) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (node (lf 12416606359) (lf 1035940071326990412) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825607806998102042) (lf 124807723843652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 7674566193072293806102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894308389) (lf 1135033558995271782) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091061) (lf 9371927891819419615318) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 828739303424589836) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 855768597770256410) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 8191102054232423186464) (lf 548883)) (node (lf 10846892702916925472774) (lf 117659287601196) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8338874188302428700867) (lf 9298276031209849946212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098313) (lf 999876089399181324) (lf 8121098313) (lf 8121098313))) (node (node (lf 2885787659) (lf 3309929) (lf 8191201136722760400934) (lf 2885787659)) (node (lf 103915728511117) (lf 138550545711156) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625501773) (lf 1022401787874983958) (lf 59929625501773) (lf 59929625501773)) (node (lf 17114718439) (lf 8191147080333092323342) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 891817185998585918) (lf 12013707411)) (node (lf 1080961229026295952) (lf 14630469710) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400518164) (lf 124805710577702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 8191147083631627206676) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684796045) (lf 126450682937351) (lf 12684796045) (lf 12684796045)) (node (lf 11511308765289616048152) (lf 9150666036628746534988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087639) (lf 6493893502061884063756) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 828744800982728726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7010609512704666730528) (lf 1597603)) (node (lf 3825541159) (lf 1135001672419491884) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 846753702403866636) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 6124994650483552600078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 855780692398161968) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 1135006070466052148) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062962225558880396) (lf 1022407285701640218) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919390896) (lf 855762000700489742) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 638981) (lf 7969930297422576746566) (lf 1237015)) (node (lf 31339638579221) (lf 125358687682646) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 1022435875017654328) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466033208) (lf 8191210134026410508308) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858209) (lf 136348502523988) (lf 6375858209) (lf 6375858209)) (node (lf 94905178124558541550600218) (lf 1135032458745249870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827025) (lf 8191020978444014092300) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 8191237156723686408214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3473749) (lf 8191291205416773091360) (lf 1237127)) (node (lf 3154485291) (lf 119858445107246) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1022413881966198798) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 7305604285601620901902) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174434898054) (lf 3473791) (lf 7674701319752812838968) (lf 79174434898054)) (node (lf 96218744414351) (lf 138550948364346) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 846764697520144416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 5682272796012252938260) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 15301927012) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 139653278580836) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 999902478013808700) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 7305604289999667413014) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 158331889188880) (lf 1117012563281772634) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570860085) (lf 1035953265466703956) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 7969714100451206758426) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3473755) (lf 855774095328395300) (lf 1384583)) (node (lf 33538124898341) (lf 9298140893534214635566) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564335817) (lf 1022401787740766228) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 6125057700878335901710) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 1080958476085460999) (lf 8191210156016643063868) (lf 11879456911)) (node (lf 62125695672337) (lf 8855464078357723643962) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 846766896543399972) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 6936696429023057936404) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 17046683653) (lf 14698111123) (lf 14698111123)) (node (lf 12416508055) (lf 1026932871938080844) (lf 12416508055) (lf 12416508055)) (node (lf 120410684874907) (lf 124807858061382) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783935) (lf 6125057705276382412822) (lf 17114783935) (lf 17114783935))) (node (node (lf 88255274414891845003001860) (lf 1135043454599921784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 8855473100950141190230) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 846753701934104588) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522863) (lf 882790195534528538) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 7674638256163890004000) (lf 1204357)) (node (lf 10847144907794593103878) (lf 131952938975276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 9298276037806919712880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605524254760) (lf 6051198666989325418510) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 11476770955) (lf 3457387) (lf 7969930279830390702118) (lf 11476770955)) (node (lf 130303739076749) (lf 8486421107193269551156) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1022413882503069718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 7674674275065304383502) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1144013269854748679) (lf 8191291221909447508030) (lf 14161207443)) (node (lf 3557187603) (lf 16643981390) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1022424879364341808) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7969822183543728963604) (lf 16712130791) (lf 16712130791))) (node (node (lf 103364831690892) (lf 131950455947342) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416622745) (lf 126450682986574) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 7674485122781442850828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 7674692293861860409366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3457357) (lf 7674701306558673305632) (lf 303109)) (node (lf 335909) (lf 8412697176895033917484) (lf 335909) (lf 335909)) (node (lf 98530627489893313900199942) (lf 1022425976460066828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 7010438366023221690382) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 3219847) (lf 7674737344151785357360) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 9372026952319524274228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1022421579353014298) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7969876223440722624526) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 688133) (lf 8191327255104513048646) (lf 14429642899)) (node (lf 33538930286613) (lf 138552827412566) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 855787289937690684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16711884985) (lf 8191237155624174780436) (lf 16711884985) (lf 16711884985))) (node (node (lf 4228079631) (lf 1026938371710943318) (lf 4228079631) (lf 4228079631)) (node (lf 105016045559979) (lf 1144040757645852750) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564335777) (lf 7674521151578461880332) (lf 14564335777) (lf 14564335777)) (node (lf 3277077) (lf 7969930271034297679894) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204807) (lf 3424599) (lf 8191102056431446442020) (lf 204807)) (node (lf 3959775267) (lf 136351119769646) (lf 3959775267) (lf 3959775267)) (node (lf 598087) (lf 855762001170251790) (lf 598087) (lf 598087)) (node (lf 8389501029) (lf 8191048001141289992206) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 8926117895) (lf 7674728341350577111096) (lf 1140973581)) (node (lf 131404458745999) (lf 8412634134196832010298) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579145) (lf 1022424878290599968) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 7010438369321756573716) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 16107044869) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 139653412798566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711884953) (lf 1022431477373730878) (lf 16711884953) (lf 16711884953)) (node (lf 14020088509751603462204) (lf 6051252714582900473878) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 1117019159478976596) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 7231916387398939181068) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162407) (lf 8191102050933888303130) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3342685) (lf 936838888621211684) (lf 1384581)) (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 1022413882368851988) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 8191093037137563779086) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 11678031918) (lf 8191246184813662093372) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 13690847308) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 936838889090973732) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 720657310414012436) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868947) (lf 112159246417996) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819161239) (lf 8412679180088710447180) (lf 12819161239) (lf 12819161239)) (node (lf 1126020317460381850) (lf 124808529150032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9408965512754617893054) (lf 7010510428015306260502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499043) (lf 9297942734051098345516) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 7584145509) (lf 8191210129628363997196) (lf 7584145509) (lf 7584145509)) (node (lf 3309873) (lf 8191327230915257237530) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 6936714450018637217824) (lf 90119)) (node (lf 125906229502117) (lf 8043591158634331406380) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 9298194960918998990938) (lf 4765294659) (lf 4765294659)) (node (lf 7584145481) (lf 7969885229540465754124) (lf 7584145481) (lf 7584145481))) (node (node (lf 1384601) (lf 3457381) (lf 7674638259462424887334) (lf 1384601)) (node (lf 103915728511147) (lf 12080283700) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1022424877485293588) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 747675609643401230) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 837768495663366196) (lf 8191327249606954909756) (lf 1543675923)) (node (lf 132503030849681) (lf 126457528238156) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 1022413883576811558) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 738671708923527188) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894363) (lf 1026932874287022156) (lf 12684894363) (lf 12684894363)) (node (lf 1107989974287270038) (lf 9371927886321861476428) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 68725718556749) (lf 1130525566756962392) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072825) (lf 7674638250666331865110) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1335431) (lf 3195205) (lf 7010591498306157215776) (lf 1335431)) (node (lf 127005338427555) (lf 918828887621337132) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 1022399588180606988) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 7305577264003856629774) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3457393) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 1135006070466002996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1022431474689376278) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194321) (lf 7674692289463813898254) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801122323) (lf 102263641767994) (lf 8191246189211708604484) (lf 46732801122323)) (node (lf 12148170899) (lf 15301640276) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1022435874480783408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089207) (lf 7969840197942238478356) (lf 2089207) (lf 2089207))) (node (node (lf 4228128795) (lf 139647037456462) (lf 4228128795) (lf 4228128795)) (node (lf 1116994424494424216) (lf 1144031961552699470) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587355) (lf 6051198665889813790732) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3178833) (lf 7674728328156437577760) (lf 1613957)) (node (lf 11879653543) (lf 810743596075876398) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 1022398488803180558) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 675618015605342222) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 8191327243009885143088) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 12482936890) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 1022435873004388378) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 8191246159524894654478) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 14362402902) (lf 999917870841036888) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 136354072559706) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022425979681292348) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8191327227616722354196) (lf 1007675) (lf 1007675))) (node (node (lf 6375858199) (lf 1080981567373705302) (lf 6375858199) (lf 6375858199)) (node (lf 105015911211163) (lf 981902372551442516) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 7231844329804901122060) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 999881586957320214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3227993) (lf 7010591500505180471332) (lf 335889)) (node (lf 11745452195) (lf 981880382318821422) (lf 11745452195) (lf 11745452195)) (node (lf 663625) (lf 1022431474152505358) (lf 663625) (lf 663625)) (node (lf 7315497005) (lf 7010483402019495477262) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 11543085061) (lf 936849883737489464) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 1080966172667134010) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 124805307924512) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 16644087928) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 139654620758136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608357357961242) (lf 1022425980218163268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 7010483406417541988374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476983971) (lf 1135032459483644004) (lf 11476983971) (lf 11476983971)) (node (lf 16980091067) (lf 8412697199984778100822) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 7231952416195958210572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 8191183115727181119514) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 8191093047033168429088) (lf 286731)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 7584129065) (lf 8191291194421656813580) (lf 7584129065) (lf 7584129065))) (node (node (lf 1138699) (lf 3457383) (lf 828753597075750950) (lf 1138699)) (node (lf 103915460059277) (lf 126455917625396) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 1022435872601735188) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 7674638246268285353998) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 12080701492) (lf 882809986743828542) (lf 3422773267)) (node (lf 1080961229026328744) (lf 139651667968076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632852) (lf 936839988602601510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7010555462912068419604) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 117653516173319) (lf 10805747853) (lf 10805747853)) (node (lf 1515577) (lf 9150621000632472748108) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 5682236762817187397644) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7010591492808599076886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7969822190140798730272) (lf 1597579)) (node (lf 1384489) (lf 963864884029276204) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1022408384273760268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 5682272792713718054926) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 8191201142220318539824) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 1035926877187506228) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 1130525562327777302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177905) (lf 7305766415188206534670) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 13690830853) (lf 972885277826285636) (lf 12147925139)) (node (lf 12550824099) (lf 16912449620) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1022424879901212728) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7674701299961603538964) (lf 2039929) (lf 2039929))) (node (node (lf 6375612439) (lf 125353386082388) (lf 6375612439) (lf 6375612439)) (node (lf 33539064422427) (lf 1035953265466703950) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967054545) (lf 7674512144379207122956) (lf 14967054545) (lf 14967054545)) (node (lf 3293453) (lf 7674728322658879438870) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3342673) (lf 8191246169420499304480) (lf 319495)) (node (lf 12416589993) (lf 11677581358) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1022405085873045518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 6789095451536813932558) (lf 1663147) (lf 1663147))) (node (node (lf 5301985295) (lf 3383707) (lf 846777891189915704) (lf 5301985295)) (node (lf 131404458762415) (lf 126456320278586) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434573) (lf 1022408385615937568) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 972855591012335630) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447589) (lf 131956697071716) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048106303450790821912) (lf 1022435875286089788) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 6789095455934860443670) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613844475918) (lf 1026940570734198874) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 9224227823600260169882) (lf 1117010363385823316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 6936714439023520940044) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 7231844337501482516506) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 7231970443788607258660) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1135002771931119662) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 999877189246369806) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 7969714093854136991758) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 94567060373548) (lf 999900278654992440) (lf 5436219409)) (node (lf 26941189365777) (lf 8412679170193105797178) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933395) (lf 1022408385884373028) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 6051252713483388846100) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107127827) (lf 16912523388) (lf 6107127827) (lf 6107127827)) (node (lf 12819308711) (lf 1135019264605536332) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066955) (lf 1022439174357893188) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457101795695841518534718) (lf 7969714098252183502870) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1144040757645852677) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 8486529212276024311894) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 8191183108030599725068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 8191210137324945391642) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 6789194540624220913696) (lf 548899)) (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 9298240003512342544486) (lf 1613893) (lf 1613893)) (node (lf 8121098281) (lf 5534689832924518449166) (lf 8121098281) (lf 8121098281))) (node (node (lf 1812062219) (lf 3342697) (lf 855775194840023078) (lf 1812062219)) (node (lf 130304812916909) (lf 139650057355316) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 1022405086409916438) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 6936804512115580141582) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 1035926879268028468) (lf 8191246185913173721150) (lf 14161191059)) (node (lf 1080961228892078224) (lf 15301640270) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 999890383385903142) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7010591491709087449108) (lf 8523800679) (lf 8523800679))) (node (node (lf 846764701211852940) (lf 126452897726542) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1405189058262794264) (lf 9372026965513663807564) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451407) (lf 6789041407241773760524) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 8191183113528157863958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7969840204539308245024) (lf 7158066364012550996100)) (node (lf 335911) (lf 1135001672419541036) (lf 335911) (lf 335911)) (node (lf 47834058006599) (lf 1022420478901846028) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958125) (lf 6493929531958414721038) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 8191210149419573297200) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 1144013269855010868) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027648652) (lf 1022418280818081818) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974965) (lf 8191210130727875624974) (lf 974965) (lf 974965))) (node (node (lf 5838659603) (lf 1089614) (lf 936857580318883910) (lf 5838659603)) (node (lf 33538661834773) (lf 126458199326806) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 124806918537272) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130777) (lf 7305793440084505690132) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812127759) (lf 138547525812308) (lf 1812127759) (lf 1812127759)) (node (lf 94905178115550791936065562) (lf 1144039658134208590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14966988961) (lf 5903633720499123699724) (lf 14966988961) (lf 14966988961)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3490133) (lf 972865486616985632) (lf 1368199)) (node (lf 3959791659) (lf 125356003328046) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1022418280012775438) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 7674539167076483022862) (lf 8389533805) (lf 8389533805))) (node (node (lf 95667176464518) (lf 3506559) (lf 7969849224932702535736) (lf 95667176464518)) (node (lf 105015105904783) (lf 139650460008506) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540187664) (lf 1022420480244023328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 5903633724897170210836) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 15435874309) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025317) (lf 131956831289446) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885015) (lf 1022439173821022268) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675216444) (lf 7674539171474529533974) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319065) (lf 1135026961925505114) (lf 1319065) (lf 1319065)) (node (lf 68723570860077) (lf 1080989262411497556) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 6494001588452941152268) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 720660608948895770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3490139) (lf 8191210142822503530532) (lf 1646727)) (node (lf 24741897609229) (lf 9371972905825460846638) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 1022405086275698708) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16980484269) (lf 6493992582353198022670) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 1116987274514333740) (lf 7969876248729490063420) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9298185936127558189114) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7010483405318030360596) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 17046741118) (lf 12550627467) (lf 12550627467)) (node (lf 16577405079) (lf 1035940071327039564) (lf 16577405079) (lf 16577405079)) (node (lf 1126021967331868874) (lf 1022439174492110918) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114718431) (lf 738672808435154966) (lf 17114718431) (lf 17114718431))) (node (node (lf 95119098552483) (lf 1144052852273938439) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 9150621006130030886998) (lf 69823216705583) (lf 69823216705583)) (node (lf 1071983720075411622) (lf 7674701295563557027852) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211569) (lf 8191246166121964421146) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 7969786161343779700768) (lf 1335429)) (node (lf 11342766243) (lf 136350985551916) (lf 11342766243) (lf 11342766243)) (node (lf 97926681079912863791333380) (lf 9372081028500401651824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 6493920524759159963662) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3539307) (lf 8191291208715307974694) (lf 13624254603)) (node (lf 130304812884109) (lf 9371864822732938641460) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 846759199962005526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211025) (lf 7969822180245194080270) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013756563) (lf 12482723845) (lf 972881979291402302) (lf 12013756563)) (node (lf 3959840787) (lf 16912449614) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 1022425978875985968) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 828743701471100948) (lf 16712130775) (lf 16712130775))) (node (node (lf 103364428988556) (lf 136347495546885) (lf 103364428988556) (lf 103364428988556)) (node (lf 16711622837) (lf 138546787287118) (lf 16711622837) (lf 16711622837)) (node (lf 6376054863) (lf 7969633027961332547596) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7969840199041750106134) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3490125) (lf 7969849211738563002400) (lf 565253)) (node (lf 3825606697) (lf 8855473077860397006892) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1022431474018287628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 7231799294908138962958) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 3375485) (lf 8191246178216592326704) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 9372062981116543303732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61029271347279) (lf 1130507970409906202) (lf 61029271347279) (lf 61029271347279)) (node (lf 1007735) (lf 882783598464761870) (lf 1007735) (lf 1007735))) (node (node (lf 963853893275631750) (lf 1089620) (lf 999907975236386886) (lf 963853893275631750)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1022421581634715708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 8191246162823429537812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375563279) (lf 1026938371845161046) (lf 6375563279) (lf 6375563279)) (node (lf 105016045559963) (lf 1135039055815114830) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777825) (lf 675616916093714444) (lf 1777825) (lf 1777825)) (node (lf 3293461) (lf 936831192039817238) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335879) (lf 3473751) (lf 6789194542823244169252) (lf 335879)) (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 1022421578547707918) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 6051252710184853962766) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 9060384773) (lf 7969876246530466807864) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 9298077849736501100602) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 1022425977802244128) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 7231799298206673846292) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 16107217008) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117012018962432152) (lf 1022435875420307518) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549821) (lf 6125039690877872898070) (lf 16980549821) (lf 16980549821))) (node (node (lf 2885984291) (lf 1035953267681312868) (lf 2885984291) (lf 2885984291)) (node (lf 12685107381) (lf 1144040757645852756) (lf 12685107381) (lf 12685107381)) (node (lf 1099008066820260036) (lf 7305703363693911605260) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211559) (lf 7010555466210603302938) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3318163) (lf 8191291207615796346916) (lf 1646725)) (node (lf 33538124849165) (lf 837768491972378676) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1022418280415428628) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 6789149494732342476814) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 11677319175) (lf 7969930291925018607676) (lf 11879587985)) (node (lf 97318524526761) (lf 13690896460) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 1022431475628900388) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 8191075026037589147668) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073868939) (lf 963882479503720524) (lf 120409073868939) (lf 120409073868939)) (node (lf 16577454231) (lf 8486466156383682871372) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956382669815962) (lf 1022439175163199568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089213) (lf 7305658333195195957270) (lf 2089213) (lf 2089213))) (node (node (lf 125905692565667) (lf 98967589650476) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 8121016421) (lf 7674728317161321299980) (lf 8121016421) (lf 8121016421)) (node (lf 3375413) (lf 999883785980575770) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 7010501426313609642016) (lf 155655)) (node (lf 6641602578041397330052) (lf 102266124582956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 9371981937213971415130) (lf 13356277955) (lf 13356277955)) (node (lf 8121016393) (lf 8191246158425383026700) (lf 8121016393) (lf 8121016393))) (node (node (lf 1646745) (lf 3506533) (lf 7969786164642314584102) (lf 1646745)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1022425976996937748) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 8191102044336818536462) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 12080021509) (lf 999902477678247996) (lf 1812111379)) (node (lf 132503030833321) (lf 131955086458956) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327672045637) (lf 846767996055027750) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 7674593213570546450452) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 1035940073541779532) (lf 10403094669) (lf 10403094669)) (node (lf 1107986675349635222) (lf 8486529206778466173004) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1567303803656110156) (lf 124809468690524) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2072817) (lf 7969786155846221561878) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1597575) (lf 3227973) (lf 7231952427191074488352) (lf 1597575)) (node (lf 15503515811) (lf 8412634126500250615852) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 1022401787203895308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007727) (lf 7674512145478718750734) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 3482023) (lf 828759094633889840) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 1144013269854961716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1022435872735952918) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194289) (lf 7969840194643703595022) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 7969930296323065118788) (lf 10182836929063844724740)) (node (lf 1532083) (lf 15435874388) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 124806381666352) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 846758099980615700) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612443) (lf 117656804573268) (lf 6375612443) (lf 6375612443)) (node (lf 1531963) (lf 1080983764853276750) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 6124985642184786214924) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 7969849206241004863510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211601) (lf 882793494069411872) (lf 1105927)) (node (lf 12416524455) (lf 102266258800686) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 1022399588314824718) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 8191029986742780477454) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3506557) (lf 999895880608481328) (lf 1171471)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 124804905271322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 7969930266636251168782) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 14630469637) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 936852083230507068) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 999880487445692436) (lf 2072827) (lf 2072827))) (node (node (lf 6375858191) (lf 1117010364392734806) (lf 6375858191) (lf 6375858191)) (node (lf 9224227824150620029098) (lf 1026938369496236116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811075) (lf 7674566187574735667212) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 6493974574551758274586) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3277145) (lf 7674674287159932289060) (lf 598033)) (node (lf 12550791339) (lf 1026916379263615022) (lf 12550791339) (lf 12550791339)) (node (lf 729161) (lf 1022435872199081998) (lf 729161) (lf 729161)) (node (lf 16175177957) (lf 7231844330904412749838) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 11543814188) (lf 8191291218610912624696) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1135009369000886330) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 137999447457824) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 16643981319) (lf 14564139161) (lf 14564139161)) (node (lf 12819308723) (lf 139654889193596) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357895706) (lf 1022431477776384068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 7231844335302459260950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1080990363466727526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 8855419057754612645974) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 846761398515499034) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 6789149504627947126816) (lf 548875)) (node (lf 8412526040113757855876) (lf 11543363628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 9298194966416557129828) (lf 14161600707) (lf 14161600707)) (node (lf 8121000009) (lf 972854491500707852) (lf 8121000009) (lf 8121000009))) (node (node (lf 1006739467) (lf 3506535) (lf 8191183122324250886182) (lf 1006739467)) (node (lf 103915728511141) (lf 131953475846196) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 124804502618132) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 7969786151448175050766) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 98965106835508) (lf 8191237178713918963774) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 688206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974708232082422267924) (lf 1022431475763118118) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 7674638249566820237332) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894357) (lf 117656804573262) (lf 12684894357) (lf 12684894357)) (node (lf 66524279119897) (lf 9298194953222417596492) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909938767) (lf 5903597691702104670220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 7674674279463350894614) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3162439) (lf 828750298540867616) (lf 1335443)) (node (lf 2751782949) (lf 1026915279751987244) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 1022413881831981068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 5903633721598635327502) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 34637904994347) (lf 1080962874132299828) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 1022405086678351898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 7674701296663068655630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 13691297868) (lf 8191327254005001420868) (lf 12147957909)) (node (lf 12550824083) (lf 17046683732) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 936849884207251512) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147481) (lf 7969849205141493235732) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228128783) (lf 126452897726548) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124558541550665770) (lf 1080989262411497550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827033) (lf 7969660049559096819724) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 7969876227838769135638) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3375445) (lf 7969930276531855818784) (lf 581639)) (node (lf 828759099802173604) (lf 11677630510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575462789254) (lf 1022407284896333838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 7010456380421731205134) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 7231979461982978293816) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 131953878499386) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 1022413883174158368) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 8191327224318187470862) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 15301640197) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 136354743648356) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 103360737542204) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 7010456384819777716246) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613441822734) (lf 1026940570868416602) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1548349) (lf 1135024762163740756) (lf 1548349) (lf 1548349)) (node (lf 1859779) (lf 7674584201973245181964) (lf 1859779) (lf 1859779)) (node (lf 3293473) (lf 7305631313796454940698) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1187975) (lf 3391835) (lf 7674692301558441803812) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1144009971320078382) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1022439170734014478) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 720654011879129102) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 1026915279751708679) (lf 7969849227131725791292) (lf 9731956877)) (node (lf 62125695688749) (lf 8412697184591615311930) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1022413883442593828) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 6493974571253223391252) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107389979) (lf 16912449543) (lf 6107389979) (lf 6107389979)) (node (lf 12819308695) (lf 1144026463994495052) (lf 12819308695) (lf 12819308695)) (node (lf 122610245066907) (lf 1022431477910601798) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783983) (lf 720658409925640214) (lf 17114783983) (lf 17114783983))) (node (node (lf 88253503491431971867082756) (lf 1144040757645852679) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 8855464093750886432854) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 7674692288364302270476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 7674728324857902694426) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7010555469509138186272) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 125355869110316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042021443) (lf 9298276032309361573990) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160192310947151912) (lf 5682263785514463297550) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 9597722763) (lf 3359083) (lf 8191210143922015158310) (lf 9597722763)) (node (lf 103915460010125) (lf 918833285667848244) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1022407285433204758) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718383) (lf 7010591488410552565774) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1116991672560844852) (lf 7969930293024530235454) (lf 10403111059)) (node (lf 1466419) (lf 15435874382) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1130525563401519142) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 7231952420594004721684) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971266199692) (lf 131950321729614) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511308765289616048152) (lf 9372081008709192351820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087631) (lf 7010402336126691033100) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 7010609507207108591638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3342663) (lf 846764697050382368) (lf 106501)) (node (lf 3288670245) (lf 8412679162496524402732) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 1022421578413490188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941731) (lf 6789077437138304417806) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 3449251) (lf 7674728336952530599984) (lf 11610988683)) (node (lf 34637904994319) (lf 8486529193584326639668) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139655) (lf 846761398985261082) (lf 44535523139655) (lf 44535523139655)) (node (lf 958563) (lf 7305793436785970806798) (lf 958563) (lf 958563))) (node (node (lf 10256777027746147745798) (lf 638983) (lf 8191291226307494019142) (lf 10256777027746147745798)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 138001058070584) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130745) (lf 7674728321559367811092) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228079639) (lf 139646433132551) (lf 4228079639) (lf 4228079639)) (node (lf 94905178124557991190806554) (lf 1117019159478976590) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826977) (lf 7010438364923710062604) (lf 1826977) (lf 1826977)) (node (lf 3195157) (lf 891795195766030358) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3359063) (lf 8191327234213792120864) (lf 1630343)) (node (lf 3020251147) (lf 126455514972206) (lf 3020251147) (lf 3020251147)) (node (lf 5436416071) (lf 846754801915494414) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 7969687072256372719630) (lf 7584194637) (lf 7584194637))) (node (node (lf 95667109314694) (lf 3539327) (lf 855785090444673080) (lf 95667109314694)) (node (lf 105015105872015) (lf 918836583800078394) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 1022421579755667488) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056439) (lf 6493929535256949604372) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 15436128358) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 136354877866086) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 1022424880303865918) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050138345532) (lf 693636812161368086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319057) (lf 1144034160575987719) (lf 1319057) (lf 1319057)) (node (lf 68723570810925) (lf 1117018059967332436) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 7674593209172499939340) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 8191075029336124031002) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3539291) (lf 7674728330355460833316) (lf 1187973)) (node (lf 33538393350181) (lf 8855473078959908634670) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1022407285298987028) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7674584203072756809742) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 882808887232200764) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9372026955618059157562) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 7674566191972782178324) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 17046757502) (lf 14698111115) (lf 14698111115)) (node (lf 12819259543) (lf 1117004865827668044) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868826) (lf 1130525565549002822) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114718399) (lf 8191093041535610290198) (lf 17114718399) (lf 17114718399))) (node (node (lf 99517145063587) (lf 1144052852877934716) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 9298194958719975735382) (lf 8523341883) (lf 8523341883)) (node (lf 1108012517094375590) (lf 7969849200743446724620) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244337) (lf 8191291202118238208026) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 792721501521838112) (lf 1597573)) (node (lf 11745435815) (lf 138550008840236) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115941660810297348) (lf 138001326563388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 6789068429939049660430) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3285391) (lf 8191327237512327004198) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1026919677798498356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1022420479572934678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722499121) (lf 828740402936217614) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 12483338298) (lf 8191327250706466537534) (lf 14161240211)) (node (lf 1482931) (lf 17046683726) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151174) (lf 936845486160740400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040055) (lf 7010609506107596963860) (lf 2040055) (lf 2040055))) (node (node (lf 103364831641740) (lf 138547525812302) (lf 103364831641740) (lf 103364831641740)) (node (lf 16711622825) (lf 1026938369496236110) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 639588119074684940) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 846759199492243478) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3408207) (lf 855771896305139744) (lf 1155205)) (node (lf 401449) (lf 9298194935630231552044) (lf 401449) (lf 401449)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 7305586271203111387150) (lf 1958115) (lf 1958115))) (node (node (lf 13758505101) (lf 3391869) (lf 936845485690978352) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 9372080995515052818484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 1022424877887946778) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 8191237152325639897102) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 688135) (lf 972891874896052304) (lf 1253401)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 882808887701962812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7969930269934786052116) (lf 1024123) (lf 1024123))) (node (node (lf 6375858203) (lf 1035945570965700694) (lf 6375858203) (lf 6375858203)) (node (lf 103916399648923) (lf 1144046255204073550) (lf 103916399648923) (lf 103916399648923)) (node (lf 1712289) (lf 8191029985643268849676) (lf 1712289) (lf 1712289)) (node (lf 3326229) (lf 8191291199919214952470) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598023) (lf 3490135) (lf 7010555471708161441828) (lf 598023)) (node (lf 11611234467) (lf 139649654702126) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1022424877082640398) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 6493974567954688507918) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 882806688208945208) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 102260219166778) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 1022431475360464928) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 16107044871) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 138001460723774) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 6493974572352735019030) (lf 16980484285) (lf 16980484285))) (node (node (lf 11208532131) (lf 1080989263955099748) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 1117024657037197396) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260004) (lf 7674638245168773726220) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227943) (lf 792718202986954778) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3514795) (lf 8191327236412815376420) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 837768492375031860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 846758100450377748) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 6936723447322287325198) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 11678048302) (lf 936852082760745020) (lf 14027071633)) (node (lf 97318524526737) (lf 117661435084876) (lf 97318524526737) (lf 97318524526737)) (node (lf 981902380672499858) (lf 1022435873675477028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980582645) (lf 7010501419716539875348) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983751221386) (lf 981896877879017548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16577257623) (lf 9298122895628379537484) (lf 16577257623) (lf 16577257623)) (node (lf 51133398294605) (lf 124809066020952) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089209) (lf 8191102048734865047574) (lf 2089209) (lf 2089209))) (node (node (lf 125906229436579) (lf 7527082324569524437036) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 9372081014206750490710) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913040457) (lf 7969876222341210996748) (lf 6913040457) (lf 6913040457)) (node (lf 3424565) (lf 6125057710773940551712) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548871) (lf 3309881) (lf 7969732118148251156512) (lf 548871)) (node (lf 8412490009117514285188) (lf 837764094328520748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 9372026973210245202010) (lf 13624713411) (lf 13624713411)) (node (lf 8121098341) (lf 7969930265536739541004) (lf 8121098341) (lf 8121098341))) (node (node (lf 1646761) (lf 3408231) (lf 792724800056721446) (lf 1646761)) (node (lf 103915460059301) (lf 119858847760436) (lf 103915460059301) (lf 103915460059301)) (node (lf 981896882577490058) (lf 936830092997951508) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735119) (lf 7010555459613533536270) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 12080685108) (lf 7674728344649111994430) (lf 3422724115)) (node (lf 132503030833297) (lf 136353133035596) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995510293) (lf 1022424878693253158) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 747678908178284564) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845205) (lf 1080976068271767559) (lf 12684845205) (lf 12684845205)) (node (lf 1107989974287171734) (lf 9150611993433217990732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1567320846287716436) (lf 5460875833932270125068) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2040049) (lf 792716003963699222) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1204363) (lf 3260741) (lf 7305739403486046912544) (lf 1204363)) (node (lf 15503581351) (lf 9298077842039919706156) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 1022405085738827788) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 666610816350584846) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 8191183127821809025072) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 981883680853753908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 124804636835862) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 846754801445732366) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 1080966174076698682) (lf 936856480807256132) (lf 10182981044251920580612)) (node (lf 1466531) (lf 16107044948) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 846777891659677752) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 8191201126827155750932) (lf 2023655) (lf 2023655))) (node (node (lf 2214780943) (lf 119855827861588) (lf 2214780943) (lf 2214780943)) (node (lf 34638710399003) (lf 1135026961187029070) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 6789068428839538032652) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 855766398747000854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3244369) (lf 8191237162221244547104) (lf 122887)) (node (lf 11879653541) (lf 8412553062806469427246) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 1022401787338113038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 5903651735997144842254) (lf 2056395) (lf 2056395))) (node (node (lf 3154255887) (lf 3539325) (lf 7010609525898806263864) (lf 3154255887)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1130525562596212762) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 936826793993306126) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 14630821978) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 139652607492186) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 1022431477239513148) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 5903651740395191353366) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613844508694) (lf 1135024762902249558) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 9224227824150620029082) (lf 1035945568885194836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 720652912367501324) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335897) (lf 3293529) (lf 828752497564123172) (lf 335897)) (node (lf 11745452171) (lf 1035923578652573742) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 124804099964942) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 7305631307199385174030) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 11543830572) (lf 972878680756518968) (lf 3288604689)) (node (lf 1450033) (lf 1026922976333430842) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1022439171941974048) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 693635712649740308) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416606375) (lf 1026932871938031692) (lf 12416606375) (lf 12416606375)) (node (lf 104576584816600607743361050) (lf 1022435875822960708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 7305631311597431685142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1117019160485757030) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 9298140915524447191126) (lf 139100905971885) (lf 139100905971885)) (node (lf 7986798631) (lf 7969822179145682452492) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 7969849208440028119066) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 7674593220167616217120) (lf 286739)) (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 9298240002412830916708) (lf 14161633475) (lf 14161633475)) (node (lf 8120999977) (lf 8191327223218675843084) (lf 8120999977) (lf 8120999977))) (node (node (lf 1812045835) (lf 3211625) (lf 846767995585265702) (lf 1812045835)) (node (lf 97318390243469) (lf 136351522422836) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1022439171136667668) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 792711605917188110) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 98965106884660) (lf 7674737351848366751806) (lf 10403094675)) (node (lf 1080961229026328720) (lf 14362001486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 1022435873809694758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 792714904452071444) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894349) (lf 119855827861582) (lf 12684894349) (lf 12684894349)) (node (lf 1405154423310975000) (lf 9371981929517390020684) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825364451415) (lf 6124958620587021942796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 7969822184643240591382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8191183119025716002848) (lf 1597587)) (node (lf 3288670247) (lf 1035922479140945964) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 1022418279878557708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 6051207674188580175886) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 7969849220534656024624) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 1116991671688134708) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027697804) (lf 1130491477735243802) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16174948529) (lf 7969849201842958352398) (lf 16174948529) (lf 16174948529))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 999906875724759108) (lf 810731505810817156)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1022431476971077688) (lf 118211661586583) (lf 118211661586583)) (node (lf 8120901689) (lf 855765299235373076) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375612431) (lf 131950455947348) (lf 6375612431) (lf 6375612431)) (node (lf 94905178124558541550665754) (lf 1117018059967332430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967054497) (lf 666609716838957068) (lf 14967054497) (lf 14967054497)) (node (lf 3162383) (lf 882787996511272982) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3424597) (lf 936836689597956128) (lf 1171591)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 1022408384407977998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 7231817309306648477710) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 3441023) (lf 7305766438277950718008) (lf 783705509597364358)) (node (lf 105015105904807) (lf 136351925076026) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396576851988690042896) (lf 1022418281220735008) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 999877188910809102) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 134702859493557) (lf 138553766936676) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691900403601361141784) (lf 124807186972732) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14020088513050675347548) (lf 7231817313704694988822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1318945) (lf 1080983766262743130) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 1135026961187029076) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 738667310877016076) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 7674566195271317061658) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3440987) (lf 846766896073637924) (lf 1253511)) (node (lf 1417261) (lf 9150566940944269787182) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1022399588717477908) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 8191075022739054264334) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 1080958477495304236) (lf 855787289467928636) (lf 10805715087)) (node (lf 62125695688721) (lf 8486529196882861523002) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586627) (lf 1022418281489170468) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 6789122476433113088020) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 16577454265) (lf 963882476215369804) (lf 16577454265) (lf 16577454265)) (node (lf 122610245001371) (lf 1022435875957178438) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783967) (lf 8191075027137100775446) (lf 17114783967) (lf 17114783967))) (node (node (lf 88255274378863047984037892) (lf 1135039056419192944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9150611998930776129622) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 7969840193544191967244) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506479) (lf 7969876230037792391194) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 7231916398394055458848) (lf 1138821)) (node (lf 10847144907794660253702) (lf 126455380754476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55531042086981) (lf 9372081023002843512934) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196221107966115880) (lf 5903624714399380570126) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10403029131) (lf 3391851) (lf 8191246172719034187814) (lf 10403029131)) (node (lf 130304812884133) (lf 8043699249423435006004) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1022408384944848918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788341934) (lf 7305739393590442262542) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 1144013269854748677) (lf 936853182272372798) (lf 12013723795)) (node (lf 3959857203) (lf 16107044942) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 846773493613166640) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7674674278363839266836) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690900) (lf 131948912164871) (lf 103364831690900) (lf 103364831690900)) (node (lf 12416622761) (lf 117653516222542) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 7305550241306580729868) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 7305757412386998288406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3375437) (lf 8191201133424225517600) (lf 172037)) (node (lf 3825541157) (lf 9371909854331165917228) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1022424876948422668) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 6936651389728249266190) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 3187075) (lf 882802290162434096) (lf 13758472331)) (node (lf 34637770711055) (lf 9371972909123995729972) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 1022420479841370138) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 7674728318260832927758) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 1105998) (lf 972886377337913414) (lf 14429659287)) (node (lf 33538930286629) (lf 136353804124246) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1022439173552586808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114361) (lf 7969876226739257507860) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375563287) (lf 139647037456468) (lf 6375563287) (lf 6375563287)) (node (lf 105016045559987) (lf 1135033558256894030) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777873) (lf 7231799293808627335180) (lf 1777873) (lf 1777873)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925)))) (node (node (node (lf 139271) (lf 3408215) (lf 999887084515459104) (lf 139271)) (node (lf 3959808043) (lf 131953073193006) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1022420479036063758) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 693632414114856974) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 1105925) (lf 8191210153817619808312) (lf 1187857)) (node (lf 131403384938639) (lf 918836584202731578) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1130507970812559392) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 6789077440436839301140) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 15436144742) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 936853182742134846) (lf 16711885001) (lf 16711885001)) (node (lf 114852565098911132447113276) (lf 8191048005539336503318) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 1335331) (lf 1335331)) (node (lf 1423205656064065580) (lf 1080990361923141716) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 107598678076771388835266596) (lf 8191102043237306908684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 8191093043734633545754) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3244381) (lf 8191246171619522560036) (lf 1253509)) (node (lf 26941055082509) (lf 9372026949020989390894) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1022408384810631188) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 738668410388643854) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 837765197128482862) (lf 7969885255928744820796) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 9298276008120105762874) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 7969714097152671875092) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698373275) (lf 112159112151116) (lf 14698373275) (lf 14698373275)) (node (lf 12013854871) (lf 1144026463994544204) (lf 12013854871) (lf 12013854871)) (node (lf 1126021967331803290) (lf 1022435876628267088) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114587327) (lf 6789149499130388987926) (lf 17114587327) (lf 17114587327))) (node (node (lf 125905424130211) (lf 95669054717996) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 9371981935014948159574) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 855760901188861964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 972862188082102298) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8191147090228696973344) (lf 1138823)) (node (lf 15503532199) (lf 139649520484396) (lf 15503532199) (lf 15503532199)) (node (lf 112713432342723) (lf 1022395190134030348) (lf 112713432342723) (lf 112713432342723)) (node (lf 893003) (lf 7010429358823966933006) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3375473) (lf 999890383050342438) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1035926877187457076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1022424877619511318) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 8191183109130111352846) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 12482723847) (lf 999903577189875774) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 14362001492) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1022431476434206768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7231970434992514236436) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 139646903238734) (lf 2214813719) (lf 2214813719)) (node (lf 16711622809) (lf 1080981565829988430) (lf 16711622809) (lf 16711622809)) (node (lf 8523604047) (lf 8190993956846249820172) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 8191201127926667378710) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3457359) (lf 8191210140623480274976) (lf 1220741)) (node (lf 466985) (lf 9372026947921477763116) (lf 466985) (lf 466985)) (node (lf 98531217821735768159698950) (lf 124803965747212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958091) (lf 7674521152677973508110) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 3416479) (lf 8191291214212866113584) (lf 112711552868493)) (node (lf 97318524510375) (lf 112162668904506) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 1022425977399590938) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 7969885230639977381902) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1106004) (lf 8191327260602071187536) (lf 1677910037)) (node (lf 64324987297813) (lf 126458467762266) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1022424880169648188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 936830092528189460) (lf 1040507) (lf 1040507))) (node (node (lf 4228046863) (lf 1035945571099918422) (lf 4228046863) (lf 4228046863)) (node (lf 103916399583387) (lf 1135043453861691470) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060287901856) (lf 6493974566855176880140) (lf 122060287901856) (lf 122060287901856)) (node (lf 3162391) (lf 972859989058846742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3178841) (lf 7674638258362913259556) (lf 204805)) (node (lf 12550774955) (lf 918829986730311726) (lf 12550774955) (lf 12550774955)) (node (lf 598085) (lf 1022425976594284558) (lf 598085) (lf 598085)) (node (lf 8389501005) (lf 6789122473134578204686) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 810742499986800684) (lf 8191246182614638837816) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 981886979388588090) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 972865487086747680) (lf 16174948553) (lf 16174948553)) (node (lf 2056371) (lf 7969669061156398088212) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 16107233392) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52233044189211) (lf 1022439173955239998) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548161054703804) (lf 6789122477532624715798) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476967587) (lf 1117018060839911524) (lf 11476967587) (lf 11476967587)) (node (lf 12685107373) (lf 1144046255204073556) (lf 12685107373) (lf 12685107373)) (node (lf 1062975421309026468) (lf 792710506405560332) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309863) (lf 7010591495007622332442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3375461) (lf 999889283538714660) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 112162266251316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 1022420479438716948) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 7305658328797149446158) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 95666572001326) (lf 8191291220809935880252) (lf 14027202705)) (node (lf 132503030849709) (lf 119860458373196) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076869) (lf 124805576359972) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114405) (lf 7231862348601457147924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 1026932874152804428) (lf 10805797013) (lf 10805797013)) (node (lf 855785096216887446) (lf 8412697194487219961932) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 68725718605909) (lf 138003205554264) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089201) (lf 6789194535126662774806) (lf 2089201) (lf 2089201))) (node (node (lf 99517413531813) (lf 810742496161595436) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 8855473103149164445786) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 8191237151226128269324) (lf 6913040425) (lf 6913040425)) (node (lf 3522869) (lf 6493992592248802672672) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p33024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b6936806a9103220445a88c0a52f055c0445295858a08a23dfc8b70f7d4a4e2ac8088a4fb058493e48a9917e22a43645291a52228141e889faa5230f4c1ea8a788f3f1e7c035528fa516049c946c8610f6b22e43da528b88ba153a944d2810f354a1e3e481d0a37f200c3fa47a5a37e1e92942c4e1011149965b283f314b522ae45a88ab0d91218e45788628f5f22dc3d74bfda4ca30245e0858d17f94a0e422928191721e92932d2810b1e4992940cbe70b322e9a93fc16324fb03ec044527b87a60f4446e40fd81fa022293cc0bb054549de3fc81d110f61f3293ac06b03de1f443cd479f8f3e049c44e87b8a4e7153c8e2c06b238a2192936d26d0f3949c626a926f90c649b64578846a4d70c1c04447d3915e1f4a934c0f30111499e0b28088a4cb164c5d0526384a60f4c1d8526185fe497e34782e0a4bb050c0a8851ea4b7456c379861f0e9d49661d8924b0ad1495e279840d088d49561c48381022a055c09d52438e9215dc2ba863f2485494e91e85790c9a13ec27c826124a30974019524f830640f2926c32d0656481a925c815103e21d212cc25304b207b242cc8b510b1492643e88409193207c40a488b914a222a3b2c8c910161cfc3b286c1075914fe264853ea48f06b488b5245a30a22ea921c6d90ef1478e2e191e2a4831c4c3408762a47f03c4068523d8c861b842bc51ff8fce47fa91dd1452473092c1d1520b8e96453c1e4915106560cb49055237a38a01aa8a7c74b0c9609a4135914ea46b1f24401c8af1005219e433880790f6201a435c67b10d548ce33d87629133226431852318d1e0b72917c4371d8548263a586e506560cb4904857aa45b140488e52298e9648a42ba522b8e9605dc2bb85750c9648a637283ca917b1bcc55747918f2222f2913c4cb0d4147ce3a084790cbe47ca3cbc79711761d42912c2650c9921ae3a087e710d647fa911c74b04ca0ff434a83c50db61de290fc675243d488612f83df243f0304151486b90d61d8c3cb86b311761d3a90ec8cb10d547fe3a085650ac6189c8ff47698e7e1da290dc6870ed11f9e39e88c9119a1e5c3c888bb10da15942b1861f0d6e1d3a187d1d10fcd0c2e187807f061514fe17386a08a7314fc36c8538a4331cfc3a792178fe2485639f87130d021d922f5c5c30bd51d6632f86f30eb1484e12085dca423172c2e78228a2bf457c3b148958f2e225431848738c6222ec46588948f271e4c439520f8cbe16048bac5930e7e483c3a788bb0f2e21ac4649174a41f164c23d86870e7e1acc35b876323061582906c8bf10d9482e242920882f302940bc9209890600ca903c48108fa00ca902c7632307460c4365203814a103c08e8032a4030f84339829e9113222446751ff8d7e1d8a8fec5cd0b9e00ca8fdc7150b321d8a8fcc8c31073229441c51f7917a22fc450489fa2aa227a8fac4e90afa15828f9c8cd0f2221b44648797117616043a786b70ac147c633d91ef8e7e1d928f6c66d0c9947ae2e487030cd617728f4c26505c1479e2e4866f2339479606082a08fe3474446447958f2a1fc2444c8b51111225e44b8630a3c710dc2f551e181ee0c428e6c76b239a0ae28efc63110e2229444c51dd81820a928edc4e70a391d8e39f8762a3b321ac4658836a3af05941d151d589e615028e9c86b23a3232c45d47ed914a1fb28e7c73f04ae0fcc15e876b239b1fb445288d0a3970354069802700fa04ea8e4c10d025d471e1c9806b100a471644e879ea3870ca4373811907054706202844886c7010412081dd04110d661ac86d306c546fe45c87c6a37b13cc2ba41118226044437351bb863e0f128dcc729027546de18e8382a36b1c9c8a551b388d2138a8d8c14d02a239aa8d7c23d047e404a8d6c46508c641328d5c03f02ba02228d4c5cb0bda19328d3c1dd040e0814383835ca34b077410343c380aa0f0a8d1c3d3101946868ce864d0e9205f2820c45908be41021e1c40b088d0b3e16783c303c609b28cfc46308be410a8cec74b04be19327fec23304723ff28cdc053048a02228ccc18503123bc28cbc56f0c99465612d86750a6311fc326452b8a6214ac373519385220c4a8c8c5cb0e8e1c7c373518f82fe060c1b0518d8316063c1b047d191721f42416c8b71059462e26b8088a3131cf440588130f2e1e4c45d88730ac6159435b861f0ead461e8c3875711761e5c40588a7075a18b436451878c3a188436483ad115622d440751859196202a8c1c791119945368a6857aa3031cfc1f9868904ae1da48b883b0a2d3170437c865d22d145fe18f8360a2fb17242ed517b8e521b9a8bcc2e704fd45de3a4847f0af145d639f868708f61d8c35f8560a2e705b41da516d8dea19841ea8750a2cf1cfc8b9480d8e7e45b43cb88bb22ce20343c888cd22e71d9c3b486b30c361d428b3c3af0d72459a8b8c8cd22df22fc406516d8e7e202c46483af0d821d9a8b5c317075945a60f585d6a2cf0ec43108750a2cb1cfc435886d0f2e1e4445d88cd0e9e186c3b1516382da095c2b186c70769458639f868904a21d948afc631119a225e45f8896a2bb1bac32f8750a2b71d04274857f0ac1456620284670dfe10aa8abc74102da0ec28aac8cb1191454e3c988d2a2a315e437283c8a29f15e48a6c4f909f600ca8a5c5cb0d26089c2fb51498816113a8a3c7230ef1451603e80830625) (ReplayFast.packedGroup 6 0x217623d84ed110e2234906924910ba15a426381b30a454c6e3cd87df04214c66276854522b64c5e28e885910dd4c563fc879aa62709941e25311a60e159240ac3f5102a22fa987c09d01a94c363cd87f905ed494e2be925311314c2e101835aa61323349068898a60f474c3ab53058cc21d5a8a8d20d0f2245423dfc1350f7e1e3a981c70322f94c0604e923ea5ff027406852fd862e0ed297dc65f0e9d4be637592ef8cbe160493e92a7a3a61d3a952c0f301a54a5641f8870a4fb13b42c0926388f2158292dc24704194966274925588f61582929c509109e21ba8fac4790ac947762d084f30ae5474612b83b4a39f03c406951cd84a2224a44cc4791131472e01a92a4a34f1d2492951998e8649628c9c73f2399458e1f89162a30f1cf48c3518984a646228b9c04f25dd45ae9629254a2a31cf492d514d8e924532465c041234d22e634491ce916f1d2c8a848b58e8645ca459c74b254d22be3a1916a915b014c94a48a7849649f2452c73f23a1096601c825891471d0c931489d80a2472a44dc67523b922663a091f490fb06048cc485581ee464a1d8c7430761049601b812483df00e40f741f1807207c20f6c03903d9106e01d841a883300ec20c441d80761072057c035015d02c601a80b0815700d405540ad806a02b2059c035016504d60248134819b011c06642138096084a10ac04b0429084602582108433012c10c4129806e04a210bc04b042d049e01b81268877013421d443d809a10f221cc04d087110fe026843e8ecf1cfc3b347a191961e82424c8cb10a9209e44e88268fab22743ea47a9913a1ea23fbc89d0fed20c644e8848904b22bc41247dd915e1f723dbc8af0f6d207e45788308fff207c3ff47e5903e1f9242ec87d10b9214e43e8852907721f441d47c390fa1f0a449c8a51131224645288a290f322d445947fd916a1ff2427c8b5109d207640e887890572074415487b903a224a434c81d10d1212e40e884a906b207441a482390f622423fcc87b0ff11f7e43d87de8faf21ec3eb478d91721e323ecc8b910451e2e45b878a8f4722dc3ec46c9915a1b223d0c8a70d9118c644d863080d71e8c035479b8f4201aa3ccc79b00d51e3e3cc806a802b1e3c00a478d8f1a005297bc4170cb61bdc24e80a9054a4bd60f385d6902b205440f92f391aa1daa45fc59707ea05b41d786c70e7e0ec431786c10c521dac436c8cd117e21b42b4521b8e7e486a1d6c74307590ed63a183b4875f1d0c1d743b38e860eca3a7c73d0e9d1d5e39e87568eab1cf43aa515d8e7a45723b5c73f0ed515963a085648ad31d042b445618e8215822b1c7410ac5159e3a085668baf17042eb52dd80aa4b7296dc04f25b510462e68410a47f013c91f529f8b964a7a910c67524414ae633392b8a4af015492b526184b649828dcc0512371484e2e49212a39300fc8e451c180aa4702900c25f240147ee34391faa37b1d248de51bb8e9646ea8d2c24123490b3e05182ce8453014c114444b80aa112a227c055089d112602a8448888f0154223444d80aa11328a4c05522911de63a38778a28f1d1c8a342078082081a2bbc7490aed15d63a4857487971d2c1e5457b8e9215ea2b9c7490ae515e63a4857883cb173c0f240d5809e03522fbc5cb0bed04ee028813a81a7013c06940cf809e033a068c04f01a1030e01e80c2825f00fc09745dd8b9217722f0c5c90bc117d62e585f48be7172c2f945f18b9617c22f7c5cb0bdd08160208204841b0104106420980820822105c041041510a60218428884f010c213442d808610b2215c043085510be021842e878b1d2c1e243c78e960f1a1e4c74b079145b639e916c8bbf17242ef45e38b92178a3afc7450ebd4b7e02792dea5a31cf496852af8cd24aba91ec749247948460299210a2b3010c8ac518987a605b48c491568f171e2c00a52f1908e1352977c0cf013e4bb6050864ca5d701ac09287b50f354ba65ae8a5b05da2872973c44b0b9a103437352e58c8a09ac13486e725c713d427b8032a51f052c01d928ea5c300bc0138486a2a706740cb80970185210639f8687098a1dac8a98840a5bf03cc96d52dd8816112296dc0a101a14b6613283f905c14b5e027805305bd4b562cf859d17414b4e32e81eb04f94b463a0873f18114b3e02a8538a59b0e7c9665293a08a1754804441188d611bc20845578aae4a4a966c39d01114b2e5ab84371671402e8058efb067640ba964cf411c5212e479d52c79d66446425c9112a58b014402983889f9739947b281b31f954b0e7e98f6d036639b23cbc73d0f2d4b0612b92bf87e61a243b2c73d0ec94af60a491c68ff71bc432c85c10e7a21fc3fd88bb0bae0d0c2838756a5771bc432c87518e7a1d423f1c8a50fc54ae601e804309b612ca95bc47b22b51d4e39e8752a2d7095c8b552b585061932959c20f05ce0ae2958c59f12654746276858f0ac51d963a891d10ec920fe452883e9017163c3b147978f2e202a90bc73d242e1d42947c503251d4aa638092a8a55f00f402082ff04b60a82956ce5f0676385a955c46125114aa601f8041063a0e6c1af5289a51201aa953c2c305920f2a952c06b251202ca951c68f04ca0fe417252a180ea01e4184529f8d1a17c22edc5c90bb54a7619283808bb71bfc2ed4883914a220a94dc7470e960b24200479d915e1e74035529989a6)) (q (ReplayFast.packedGroup 6 0x5366381875ea9af05d40b88032a9ab19ec38691eea71f1c1c9c751c5a38a1522433c39310ce152aa69c66f22f953460ac8529299f11ac2ad54cd880a10aa413c82710c914d629785350dcd532e3e394c98f6a0492a63c40d089d47260a991c8a98b077410254c3848617d2a60c32b04d20f12a5fc66d0846178aa5ec675054952ee39a87370dcd52e6077931ca96f11fc2bb52098dca4822a5ac4ed0ad152ce1fd9146a68713a42c99342a963092410654af8cc252b699f8762a95706fc73054a982aa04eaa53c6e50ada453c1e554a58e9e474c92a532d8f26194c9965275847249d2a51c5a70ef148262bd848524115286279853690171c5440552878f3a4a1a9e7c71d279d527e2bf9174a79f1d2c9e7549d8b4246f2a4dc247061152662d0934c8fe7038c17980ab25021fcaa4bd1ef0c520eb2a4ac3250789524e9a58427080a14da442c88310e120ee24e883b1109524621b91fb0b32234441f84c0a91f1d1c391948d863a1b9aa45c2530759522639386e6a90f168429b5485840619bc14f5483a2aa47baa40c5e90a4551fe191812b06b951f615382a303f20984019547b8db21ceaa3cc71d073646daa3bc6f507a21d4244fc89f0ec551d620992f4a71f19bc9c753a58e964e92a39c6f30e9d51c615b8210822f046408b86e6a87f50c43c744b382b250fa255c4b30c7212aaa37c32b04d20f223ddc125071e201c3dd546d8bd2084aa35c66f0bb950c63d19431042151a601a80e50f1d519e31d864b095d51961a8812ea8c701340248fb6a8c31a443bc545f8f361fe417a5275809600e40ec927504261e8c3e7878f0c1207baa2ec41928b720ac3d653e981064fa2a2cc23f2395515e1258310a8ab18cc31f84aea8a717e45f952758072180c2fc9274a8a311643ce544f810e0c42a26c31d283d512e3938693044e17c2a24c6390c960a7a252c673093f1c143af4387893e1294326437f870e1b6c1bf541b81da506aa23c11b0dcd51160178446a887040c0935441824a0024055543f8a5204ea3ebc37306d21b9a3d5c7d70f5550f63e987a701554fae9f58126a877041409354398a66111aa1bc7b5024d50d60f89433842a1e8c3e754318552033aa17c09501da0342a16c6e30dae0e12a15c6bd0d8a50a68f79427a2e20eb2a12c2470411508e1ae836128430924103541f8e3a0e02a0ed291152228741e78ad0a8370254061541989e614eaa0bca1b07a62b3a5e7c4ed09ce2f3aa0ac61b23dd504e36083aca8230dbc1b5929ea81f037406d9018a81b03a406f8e5c9dff00dc01d80391dfd502e1178216a81335bc2f48d0ea80f1404093529b81e20b2494d91728c331e6c4118618a80b198437987509577501455d86fb17c1501637686ef1565500e971853aa803095c15d53ff83b207b29fec28f040d28d632c866114694fee3a5832522f54fe636983c8a7cf0c949f353f781de034a9fac6890ed54fce0d98e62a7e30c941c153ef84ca4e9a9f6c6eb0ea54c163799304a753196c9d453eb8f521ee29f4c07d06214f9e1fc93e584ca0f2a9f1c47909394f863868766a7bf039426a9283015d4f7632f8754a7b7045409d53d98c4e15829ebc251270d4f5612f83df07894f4e32083caa7a30fd456653cf864a1b9a9e6c70d273d4f1643a87931192234c9e251938d12464a9e5c70d278d4f2631783b4a78f0fdc3b353c587ea1da43b386290d820ed29e1c3f727794f06360876aa77f0f4445753bd8d121da29ddc6f30ea54ee638788aaa76f0c9c11448b587e2095c45a53b5863a0e6c1ad53b384b60a8a9d8c0e101654ebe0b683b2a75b13a42b153ab8d2a0ff43bc53a9882e175a9d3c3db23754e261ed9388a74b0c7c97291baa747091c18853a188f61a2c26343bd877a1b9a3cac7950c614c2e383930aa73f1d3c3f88766a73b4b941e4539b8e0e45f29ccc62b0ac14e2e37a866127154e5e04a8032a72b19843a74a758d1229d29c9c5450a3d4e462a28508a71f080c2ee538d8e4a17c29c5c3d50ead4e2618f83c6a39b1a2c8e6538781961a2c15d53858c3a1d3a9c1c6eb0de62f729c0c7a111754dfe32582a2a6fb11ec065868b09891ffe3ff86c8a6f7188c3b1537989c616fa9bbc519227546fe8df82f8a6eb0c7c1ae488d87be22329b9c5b726e63f067e081a71d994dce2de85b720a94dc614b864ca64b139c992536f8cde178a9b6c61f0e9d4dae1ee875ea6d305dc905536788fe4d229b2c17722ed4d8e129831707654d86339935f87d61d7a9aec4e70a114d6e12f83c4a4db0c7c37344d1a4da13429acc79311a61d9a8b2c70d0dd645929abc6590de21d3a9aac09f01a94d4e12f91baa6a307e414f534f89d24d0a9a6c47f0ae54d2e2048426a69319d406084aea2cb45942b0861f0c4e1d3c3f88762a6871bcc2bf915122ca15844669342a68f207c42353458e9e186c3b153438c4e1d8a424c4170dee139c284884d10924d0699a851ca67f1fc43a8533d83c20812429c85311894cee2028446a673067c28f53378ea249141d753198e224c6499ac4310bdd4cce348871f08d617ba998c6910e3e17ba997c65922e94cb6462874ea65704548dc53298f26234c9205327883220ac03553258a8a1472991c66d084a45f2990c73f07ea0c5c3b5931f91522332981c66b2605494e20b9252a63b0274067488d84be0f22443c3db0791) (ReplayFast.packedGroup 6 0xd52058c22d0161551611995448137057404d47bb82921eea42ec59510b94dce2d89372a5cb1d2c97252e780aa4b9a8b1c74322c552fe1f294beab930544ae455b788c256da9aec6f326b921869088860ab0b1c34ac254918d0e5242a15c623285520562cb8814a4a71bdc92948cb8482232aab5c4652ad503f602880fcab3b0facace554b8292552a057c0df015d54961169524824f051c093546d846651b28a8c57f22a1536e33694daaba703dcae9449f87d2127aacdc3dd2b350d1e1248346aaa7054caa955df8cd6536aa8ac6352a2951960ae9464a89b0e6ca26543988d250e29fec24727f9503e06f940ea81b03aca0648ad848622b242ac24b10a9533623394cca8c31c7ca3055a988d24b728e0c4672381469602091a4aa77069c0d58e9ea4a30c8cad4524da40e49340b783c8a34f052ca9d41718182172423f91a7096219340b8817508464942aeec2ff27654df62ca937cabb723244638752abb346141d654bf8e0e080c44d94bf04c20974019832302560d82925d24b076550a630d86212851575e065868b07ee167c3b588d10fda20fc15e862f098d499e1259266abab1a4c2f955d3848e0a3c18955d1848e0812ae7c4272ae610aaae6c46101d61e3aae5c6710ebd57263978392ab8f1c942fa55c5809205143ce539b840a4e6c10355c3846617540f7c1d903dd570637f85dca8b7516c20d400d801a0332adfc26705ae4bb2adec053044a00caaddc0f325fd56e62a98538a80f04140a59406ab6f12f426755b58cd21ac2ab5c1512ad556ce078931cab634a04aba47a58f4a0742ad7c69909c51fde3fb87caab5b0294051864cab5706bc71b55a9864200caad3c0f90339569632f84790b02125a07ec15501f9568e22d84ff091a209e4138418a4db1d2c936519d911a4674ad0c17302de47f2acfc0f122e54d762c1935ca3ef11dc24b4be9a3ee1a825d4c5cd0b961b8436b85370d7711a422442e385c62e8c2ca8be885c7166c2c88ba885b70b8c32082da8c631af435d8630a9b319aca6c559da7aa19cc369875eab3746ec38295998c761d7aacbc8d50ed1565672295939d9a1464761559183f60792ac7c8c31106175aac4c32526250726ac481c8ab1b03bc97f558baa724f6c2bc45a789e6169c2b955898f86234aac3c6d30705561637594aca45b48b479855839d9a44fc25c9138aaab1a342f7544388b6100c25b9554a67704fca21452b8a564ceaac0d1b92a721b9aabfc53302755146aa684b728a155f691b88650a9955ee0749286aaf319942ee54478baa2f1208ec11d288d55de2499575811a036405655738cda1772ab8c2890c9910e625b8438aadf0764108556d88d60222ab5c72f0a9d55a624480aca913009c06842a781e6034214ec29d0c760a9aa1bc1d302cd21860168229065252222a5c54b286e2182a65d4cb03a1209e4138548905f5324417556781ca123c0565565811e02b2a28c847108a207c94094510873115421c556381de0342aa7d54f2ab1558608b813aaabf0dd41bd86e6aabb056409d555b88d6111aaacc7c703a1555e2468418aaab146c21c5553821a04eaaa8c36f06ca1b9aaa7d2810fb2125420c9451801a02b21a9c04d28a10d161a983450dcd553622a84b7099d51069409440a98b0044004849528ba02b2993c49501590d560268403264d0d1e1a28208813704bc1a383550dcd026604c809b0c994ffe29384a48f570904a62479f806e1e7a057c08d091e02ba252c15927b50f9e1f384a4859b102421642c385860b3432640b181621eac9ff554b820a0cec092554982b2149c09d55478f36201c1c75545809611642f4879b2a871f7c10a5541806200b42158085025d54fe0188208aa7b04140a585012a77049c9468548aa7314b408c813aaa6f08b40ec81f0aa6b09242ee553388ce4ceaa97c09d23f95456322952e9a530e6ca7d4c7baa2a33bc694833d18f554c606d8c62aa5f0a94a2982a2aa5b1a7c66e552b98e6052c670535f8ce61b3c9af4bd18c022f42a93c0e501652e463008b4896eb172ca938b75082e2e44a94c5f91715549e30385fb1712105c5eb5525867a4ffaa91c14f028e322aa84c0ed2a115486020803d0549547e91b872f2a3b20141ca551b81c2546604780aaa8a717242e7942497f303ac06e8c6297df17242e58bf928a62fbaa8bc33d15515456a8a8c7f066e31d2a8ac339067633ca675c239046633aaa89c03b007233d2a88c46308be3592a87c0e101d230eaa20c7b52881543607882c90621542e1a894faaa13025406754dd8d3e5372681c23d0466340aa83cc850a3231baa82c105251d540e03f807d07455406042808707452fce6bc869f1a492fc62e485cb17d62fcc3038bf0972f12dc28a8b9697b332042818d5496eb17242e58bdd16e72f542fc8bd896e32dd45b985fb16e153fe2fc8b54a9fb2a0c544841714fd53ee2e485cf29c553e66598cb1067631c2a7bc5d519b153d60268049194153ce2e485cb178e17ec5e254f18dae1b842e585cd089214f2a77c507155153b636b86e30b96173c11483ff070553ae2e485cd0855208e411879aa9bb0acca2f5315807e5372179d31505e5539e0b280890496539aa74c36305b9539e12482a0a9cb08a41c254e384920822a70cccf19920cec6394d819ae6360428c8ca8a9bf090c11454dd821e025c8fe54db87d6))) (q (q (ReplayFast.packedGroup 6 0x96c90f572382625c8a8cec3e5063e097c8ce889b03f24932b92c16d0acd5c8e1c591b6a6b70f849ad572187c65622b41d68309615c7e1fe9312ae3b0c74096839906b95c6e34885eeae3311bc21757178e0619ac2f15715808601042f15639ac7217728b9c0ef22e5494e2749252ae2702ec0ce571180da00cab87c4db26cd5a462739690ac0b07ecb02539389ce4e4a0bcd61d044205e2b86c4db2e17199cb84c47f095d5c1e0ae812eae0b05dc1328886ae07170c341847b11255c0609c84f7023d080e060946704054ee62e193b88e5b213c379873d0b82105c455872d0a114b9639492e4adff1edc42356fd82ae48e25c1c5830afe2e0ab37d66f09615bee32186e6adf31194abe56f78e361c0418f92e5110d4c2e1f2930aadeb494437356878de61cf4b4356f38b624d22b43c4e72d0d50662a9871b28315bc688285b520695bbe01483272c0a08840ef863f2c395bb62c692b6add71c74380839b0e755ba62ea841aadcf15fc9d656278afe589aa3dc6d128f5221e18f8886adcb118c3ce5145a28a4f6a8fbc41723ed5b8e209917c97b32f646ad56e18e3217bab6fc47711255b760d98eceadb71a2c44956d98a8a446a2fbc05300aa17dab6bc64b05415b562bf96ceada7021c11456d182d2158a9d5c7210b4a4eaab67c59524b1126e23c849aad9b05dcaf856cba506133ab64c3df26d15b1e0ee8384ad8b077411456c387b64da2b60c2252c055afe33785dead7b05dca4e56bb8cda45f2b5cc0370076143ab5bc66d0bbd4f4e19283fb27a652cab09c3fb2c255ad60b69646ad6716c426b95fd08555a1e2e19686802b1f7c00a56b1864e5812b57c26704c600cab56c4cb23ed1a6e20b85c108f215f432a883911261a6c24b53b58e024ed2b55c72725655aa61f280c128ce487ab53c4f30dcd5a962d094a0ad471a0c44a53e38afa4f8ab50c1370aaa059ab4fc32900655a7639385f4ac671bb4b19539189ce4e42387c6ed0e1d5a6e1138380ad331c9c1138384ad2f19c424f4e0da27a123c7064de39bca12346f1524ba496159ab4ad41b032918ae31588aaad0f1c5c45542b98fda59d415c560f8182436cb43470f8b861c3cb0755f5864257d2b49c6910e3e17c2b48c5450a155a3e1278892ad1b043c09748758e8621bc43a88ab119218b41da568b88de109ab44c1fb053d159e2be8566a1cf168cb01420387ca19d4060889b2a4206640cd820303f216f40959349095611f490380730855436e1f281d3025a593278ad0db1e2a439a8efc57d08f2477ab43c6750c825154a5e95212d0b07fc8c555f584ba57d2b41c6390c960a92b40c413095559fea178198acfb088c0f2567b808200f414e567982fa043c0ce56778d2a0ffc8a35675841e17c2245c48b0d4159ce2d194b6ace306bc74353938e224e4ab37c4d7085559b6017817cacd7088c3925669a1c6123c6f445318cce14c2392c725253d599e06585951d3d599680e8e8f034e3e1ab31c08300fa0c22b30c4770939597e07b80c2a3bf477c2b3565da70e591c90687e8acb7198c449565984960c227b2c1f90549399673281c11ec9595e7b581c11cd559567308f61038240dab29c407090d436e87385010a0e436ab28ce6d1eda070482b55abac9e56ac7cf564f8356069c754553baa76593a78acf1509fe3c62b27d02f1ebe070472f553baa763e4c0d78e34ac9b03040ce564b9da63bec0e08e169b6737246c681c11b654d4e1ec9352ac93067c7c5564789d2165423d8568a44f19f49134f2d8b2a226260cc1af1c65304e2ba85770dca192c1e44c0f9832303c2fd8c12982b181c60a44a78a0e3cb2250c4a1094e19329f2c3fd27c9159e2748566ac8b220c41c92f68acf11e42b35643880e10b2b20c46f08555666acc83c8ac7f1c642f8563d833a03dc8a9563b9d4e40d40d38f9cac7307f4019558987f25622b0bd17d2c2e109ab1bc407084d58d68588f0b0a0242bab19c7110a8a1cc2b18c15f025d111602a8445006558be1228228ac5b533c2f7562b899212aab14d2ff05b5439e8738f1b0a064372b13c4e90acd589607f8312ac47091c2ee5621881e13f2914d2290c9615dab0fcbbd180e16345fd561d85ba48fc172561b80560342b0cc22105bd585e0439615840a1772b09d4950c82451ab08c4ab095e010c903485d8d0610dc42e85eaac1f1d0427488a8ac1b0c949f384f302f613e48b58221006543068608f0f0a0642da959c68d0d624acc94f535184ba4d42b05c31d03f25812b04c1570275581e98780d5013e0f22b02c26304420792b01d5fd29ae15d42bb84fb2c03121401955ff844a0792afec4f9090615caafdc47f018219d425855f980aa4cc2afbc40d266157d60fc81e4abe7172c4d691fcabe30c7c446547589b60304a3384ab28ea226a8c5c4dd231557be241848529ae00cc09581968f2b11ec3ca9386abdb094496955eba67e576645d86292bb157a612d86690c9946662cb816d0ed21d9c31486270d7e4662af3d16d0fe24f0a0e4c6890b3e032c0e4876aa93313cca4c55e5864a0f22a12c675297a5094151531188f2160498855e387aa0944176916d25a61f963f288c6a67f4cfc8f7528589be4a12af0d477248a4efaa45c317079e522a5e8c60717a1219e0a88866a73b1d2c9ce482788ba209aa28c0e528a114ae233852a8a97052c2a5435588a6) (ReplayFast.packedGroup 6 0x1b4c962982b119a1e44a0287070d9e610cc138a14b08760ac46687912ea2233c386870716f2139c2a2859d0a3d609e1f29826b0831c3490a91ef0d0e2eaa1d4c57f075160fe386973f305560f6c1c93ef0e0e60ee1fa8ac8b0731c1c52958378e0e2d42b91d29526f9147e37486cb10b221e428f97230e6160d607780ceb0671a1c2c98762b0571c1c3828b4e94db19f433f8a6c97af1c1c380870530562f5c5ee98310afe2d3c3038b60b0635f9c5a14bdd8efe5fdc2bf8b4097af1dfc383870130612f4e5e98bdd0bf62f5a5b9cbd116e560c6593982f964660b63038b28b0571b4436585a30ae618fc3bc4c118c0217e4608582984e61272442c899110a4ea2b59d3672bf652fcb595827ac1e4652c12c67b0b3a1c543b1582388d6112a93cc66924f1608607d8312b03f009c09d581d822a02740be581b8b3e486ac0cc23f250d605e26d84aaa4671c5491952ef8b1a4bbac0ac70d0ec5604e3b49151119960460f18384b01f1fc4ba8580d88de010c02780f124cd602e0ec9544b01303dc18958078cce136c3585805ad9e2c72b99c78516bd22deb9988b686834e2c1ea81eb06822302c01c4ed0b1a4952c00c2ff054145e60549178afff4a24a8d57fd82061e7aa42c25b05fe0f94a4257fb88f2224abfcc3e929b15fb61e88a92a3330fd48cc441f88fa107a912c74b24495ba622f96e8a32b1d248ca45318e9214c2adbc0df2b6d572611f95c8af931994be457b38e2a5eca9d4c6f7275117ae38985eaaea31bccba854198b425062affc3272bfd0d1e0f08346916f0f8c0bb83c90da65fb445b543f809650fabebc68f2fad1fa63f482bc97cf168c9a64b7d97ce15f45be57dd87d21e14bee57eb810a5faabfbc77b0efe2d72bfac77f1669148602680490a415fce3008b56afe3180454557158cd65c520b8d67b0e9205c2bf7d38f16a15fb631c875eafd701f427157e98c0e2d42bf3c60716795f9681d81a71d5d5f8e060829cafc32a3452082ed13f55f7e2bf8b64afbb5364bedcb510c0e2d7abecc2570759489e32a9226afaf0bfcada57d5a6822cc2be9c60714295e762d084f32f3a1d7abe8c607164d5f3e2028428a79345bc90693c8af9b1a1ca0a57cb8e92172c3499194af931a3435853c9a79215a2be3c6590bad5b7e32f96deaf8b170432d97c088331e2c20c57c38c7e12c2be0c7430d12095c44957bf8e86094c32b889284b3183c12c5309a6121daa20cc8210c1a10628ccc8bf22e24662bdec25b0d1e0bfc16e57bb91922354409879309da163c3b586270ad15ee634782deaf6f166459757b58d0e164c3b557b38d0e16643b557b181d61e62535c68914d548b6916911eaf5f096c16f4a6b8d0e29aabd6c35103395eae0879630a7af0bb49eb57a9816e120425757a58cda481cbd28032af4f032c2cf8eb2af4b108c25443a98f224db41d48752af47032c9d057a18cca58e63839638af3f50a499f461d89d21872bcec6cb0a754ca63f893568d9349143ab461d8afe4ca430e86230d921d3abcdc63f05bd5d9621885f482e35d940b843418ffa0d02bccc68d26815a463769690af2f194c3a744d9849646aa20fc4d9083e12a29c0c5c127024d5abcac043007a12c2bbbd77729a95e4e23f95cb2f231b442b9533588ee4cd4260578f83ce0a02bc6d2fb0fe247eab2dc2572ee9505623b965aa6531cf445488ab119a2304a0a48a58b1e4ca4452578b8d0e1d8abc4c70d24655e1e8c1880aa7331d043b188cf27322332bc2d1a507095e0e18b8342af030fdc8f7577f87ea522abbec68d0e4e4d0299cc59d26715b8e2a284e70dda213cb71850caef713cc9fd47218d12165cba64561915621bc2b0462b82da1d0c45a8875101e18ac2b445a78e4218fc2d35779835e3a82bbbc8cd22de522abbac68b08ee2252b57c68f0e92199cb57515787a65d3c98248c782da15fc8ab881311921e4c4639774adb711ecb6d57758eae187cb1357738c820a8aac2c6892b095dc6332917caedf19a41505415a82a1d3a1c6c6ed0a8e0e343985601abfa58042b95497a2aa4614a4b576d82ea12142bd576b84425872bb4c6870b3e1d8abb3c23f0f755a8e2e196a2aecb190490f45eb8d0217aa95fc3d304a6198495f536da41a1e449b69626abd70c5ca1495eb28ed5d8e1f99746aec35624a608228a6831c442a284e710b24d02a02c3d32809576e1e895daaebf1944449575d885a11cabadc1050f755d668c293aeaeaf0fc4af0575584860c32ba9c17711195d462c192faad3f0c9cb4f574fa48a228ab1cd7152c710d261a486e6ad1f192c2bc54a3808200fc1b047218e42528a7c0d0151f02069c74352f79072220c2e0865b2d1e4bdaba6d2051131158e0b68597278a158aba5c59324b14e66455920d273118b639f862cae93163c9a757478d1247baba2c727253d520e0bb93e6a85705dca5b46c9a90622ea316c62d0d9222ac46488cf292d1c3e90a870f119918b6316942aae870f6cac4574182da4f14b5a55dbabb622ba912c68f24495cfe2cb934eabd31a3caf4573d8a7614e427a8448ae77090c1845739817a12bab9bc1772711513e040944eae6b1d1c34a9194a54f15fc95396d4ae6705dc8a757318196166c766572f87ca5ca2b57c47f22ee48f427c84fb2d5e1932b8fc31f07b65c7ab96c54522015cae7588fa7034e40f2b94c2ff2e4f)) (q (ReplayFast.packedGroup 6 0x24ec49f866928ea0fd49a88afb0ece47cc5909603161a1a1cb6f8257149a57a42da95ee88331c3420c519d84e21c04386919d0833234420c519d927a283c173827105fe1fb452683f504ae4e1c586493d84e21c045aa83a90e1a0f4c277d2bb1176455420cc3f50ecd09c6561870516564adc38083a907b6467446888cd241a1e4495d893b127e4da4590858115f64d0c50794a502d2527cbe8826515f624fc49e893b1272220c1ed83a90cb21cfc38085c10dd21b3c333922508ea4934586856903ae1a1c27784f1112609c412a84190bad527e1d486590e7e17045268251293d52961d4919d11a2196439f85c10da60f24ac4824f149a527eb6d8b0ca33b1c0438692410ece4f0c1f7919ca65f0fbc1fb93ef14994ade380870d07521ba432c9357273e22ec1f783f722aa49048ceca4d0da64c4c8ce8b24a2c7447c0d68ece96cf10c4aeb4b558e0a2caa504c7f10ed11c06c13870114122d8a56cc5952fa9282656c9801293e458c1d48b670cb21cf42e087010dd22824bd98b2914362cdca4c8b4308f6164cbda97d5256e1c4c1e9887116aa2b3c8e6936d14b128265b3870114125294c15932e9413282433387010d9e11fc1fa83f7159e489452c532f87524cbc5b3549fb0022b645048701293e0fbc9a98acf07e65cbc52c549f8e022c6459483a916ce1964bd98b372932527c5a1508fa1523a9c159908ea5ef11e4343974b25ee21c2c00c70116526004461870116ce5d4458358018e022c1c5b38a0907521c04c1488832752079c20b85831072196439e85c11632286c34384770cd25b7c24e983f049e02a4c008a58b07f1a242e0983f25ed60a61d48b670cb2160c20b88832752170439e982922c560fe1ec97c1159d60a641c847730525f32c1ec62f305160de128889695b32d9c1d488cd0f224d5c50487010dd260dc56c88cd0f225d4495d83cd11a2220c32c8b4312ce258c58396c328ea2b3ca028a1aa8271da43b38629282560e612b96dab06f1c045b3982b8afe2ca2c13c77f14115f5695b857f260d21d643a8568af7f11dc2cf97c52f0323449e1576589d2105c2be850eae93164c90d53c18e7e1a1c23b8893102223449e083acae471f5440244cd85de133435054a58e022d0a523c6510b06105c5239750941328243b087010e0a1e229cad3c314b149f638a9748a41717041e997bf11864aea8b1c70116312f8e2c99740973b19ec3b44a098e02282458c4a3589d215fca524a258da22f9a504c3a916ce196451a8a250e021ba456c92a70da228225bcc59529492d9e380870516c12bc60b48568946b1c143808a3516c12bb6b918f2c946b28d456cc701165129862c8927c946b0ea438086e9146a19645838b190b06105c97d8a47a3f25ab251ac70116b528963808b6294132f9c5a143a98e021c1c1d48b4c939b48748c2916287530ea43838b2293971a3c29843a9875222ec8aa8b9d146a1c343838a5312ff1a24bc043a9b05628d4ba88b9d07521c1c36589cb139a28241f2897e941327344e58b9d146a1c34c1583a90e0e1b2c512949914c2291c5708aeb14125da45f183f711a21a343f693d715e12986c15870715d92896ba88ad9280a28924bfc70d241629845b380cb0b3e4f0c467885912fe610456c497f92fe260cafa96030b422de427385452eca1472905d3672bf6135ca66842b004a583c2f749cdb05628d43868707307a1c1c59e49cbb05628d4ba8870d0e0e1b4c1ed920b2ea660f44e589cd16fe4d0e33a9826a4171ba4383982b146a0f6cba8870d0da24d0c59e936502ee260c4bf920aa68715fc9a1939514594db61fc9589233b0d3c9b64be3a3f616649a088ce973b512c1d44aeda80a285251ad82b0dd260dc383877f1696194c51a8b3d0afe1d3c45d921d2daa2c4a51ad837075228d4383894f0d961a442fb9603147308942f84a35b06e60ac38385a330725f54c1b85a30b4a162c36583a90d2217dcc1587070dd228d45f18aed13964d044609751272a1d3c5bf8a390c9e467251ad7d5306e16942c586cb07521a442fb982b0e0e1ba4274983f15d626e45ce94a50c9e197c51a919d16f160fe37486cb26324d0430f88c10e9d5f56c1b85a30b4a162c1d486910e0e5f54c1b85a330561c1cc1cc57f16795f563658b3d02da4eb4bea886eae9f159cb4dd1d32ea14db636986cb2d352bbeba7940492a315fc9b643a9875260e4344870d12a222ec8aa978092a31c1c4a7895130721c3457783a9055260ac36986d10d965d44580983f167a5b0c8bb934d29322b24200916b0b162c4c0659841841e22e2c1fc70d307b4d0c589583995de60dac13d60f23395c1690e96e68c3b1b4c36883db02ee0f24325857a87531c1c30e83a9306d4856333922495df1c1c30ec77f169218045a543a9b0561c1c386983915de0ea4b82973f16790ea61f7870d30561c1c3688b49242a233c46688590f225d441d48ad90c3a2bb4a4c934d15d6162c27385450a3a10dc570461da69e164c57043a98f220fbc386982b0dd2609c1d4861cb04f60aca0297510e0e1b3c5808951142a609c59e4aefb07260f4c20983f0e1a60ac38386d127de2bbc5769215119e23343c8975115b252649a68aeb0b16147e27385450a3d6106383983f30821c1c59e982b119a1e44a0297510e0e1b4c36592c5308652642d0897f144a582cb0158438d96) (q (ReplayFast.packedGroup 6 0x160c23b83a9082e122432c8701065e1ba49ab8607102e230c46088831072213c9d485fb093a47dc0f380e50822151c2a185bb0a12144494984eb028e532a2a3c259167616842448411075247dc2648417225e16fca4e84bd03aa4bfc75d441184b21c1c36894cd2c8610b421784110d961b345fd955517ed13be2cd8b1c87af096458583b1875213bc36586910bee0ec436883d715fe168c3bf8b05157e24b4b3b8a490cfe580c2b9822508ea57d49058a0a87af2bec1eb84ef8e0a2c221d8c7051612096458583b115f60f5e1d486590dd24a9c57c43b187f65cdc57f42598da209642c5881b0b3e4d342a383b107ea0f5c56a43b18762151c12c858b10361b449a6859f10322da21d8c5470c3a13bc12c858b10361b441d8934d0b3e1b4c36586930bee25dc1eb960315aa15d4131967d02d207e45778a208a8f1ba4380870d076213bc1d484170b065d44460884f10f2151c46188832752183c30685fb1072181c30e865904b2162c40d86d10b3e167430d8039093a125c0729299008a264446c8997131659acb0145478a8e1cc40a485108c3b1c0427783b104b2167c386861d2ea222ec8aa897f1495187640d893d08ea1c0427783a90cb209642c586d1269a167c38685c114be25fc46897c10c3a2b52277c2590b3e13ba49ec2591036162cbc84853961e205c57c483b87ea0f4c99f481d8b3e2c4240dc2590b3e165c58848178a8a1c9240ac57f26ad1c9620b975110a64d7230fc5931581186e23a8572876309642cf8b0c869f165c2ce8bc285030a04071827c84e319748e642598762186c1388259119a483492c834f09df1c1458d425989de096230dc34f0e0a186c5a244ef869e1c0438684ee8c371c9412c43b1869e0ea438086070e0a2d741a787010e1a09641d884efa4821d8c343870514d64db45db43b184b20d3c13887010e1a0ea438286d10d96233c1ed83d72b1217ec27784890afa29c4601979916fa0ec45d344ef869e096436883d70e0a2d141d48701069e2344466920d0bf609641ed95890e0a186c32e861f08ea11ec5b5866709b65ce4277461f8752197413884e9069e1cfc2e087050ad205a4443824f14d6224a30dc27109d20ea4380834f11a2220c466920d0bf609641ed95890fda1c1436986cb0c36187c2b481692be20f1c4438a27147a27e41f7824f0c76136c34492b28c3f0f6c1d487050dd211ec5b59475146113be1ed888307521c142778bb68c371c1436986cb0c42193c30d861f0ad205a4af883c7144e28f44fc83ef09b64aca12cc34f04b21c1456847258da20f5a1a7c2590da20d3c392881907ae2b2a392c34f04e21c04386934f10322cfa277c6e90d961a34a3a866709b64a7cb9d86b087631a3439285ef041e2d9a1a7c2710e021c349a783a90cb2096437486cb069e0fbc9cf87670b06181c46888cf119a220c3f6879125760f342778b4115fe0ec433384db28ea1a245098251256513be38086d10d960f5c5668abf0d1a52649a08ac487af05dcb478886869f1c04386825907521b4c1a788c1119e4aec3b183cd0d0e1a24525931315810ec6563936d14a10d3e36586d304e21c04386934f0752196412c86e907ae512c1a794ad0ec60f3446888cd0fda1e44ba8860707620fdc2778ac716822bfc1e2866709b6093c95944ef89de2b14a4c8abe89df05dc1e343b1948a293cb5e8a50869f1a1c3448a4a84b31c0438683a904b213bc3b083a5069e1004a258701075217ec1d846cd8da21b2ca4343b18e0a2d5a1a7c7050e0209c412c86cd07ea1c341d48707102e0ec440a83d710322fd42d0949921e22e341a7841721ae4434397842f08de447240ac7010e1a1c1440c88151805206638085fb07510ec640b944b0da21c141d487010e1a09641fa876b119a45bc2e08a5b102a095c5a283b102d245dc584865b27822c6a40bc6870d021c14535944b176d1b361fa88cf27c110660a681d1246a0e3a12cc70104e21c341d4832f0dd2096420c8659269e0f4c50983f5273e1d9c2c188d1119e181c5058883109e216443c8a190cce136c23f94990952284420985452726139cb1985d70a1a04cc11b87ba88330fd438283a90e0209c412c851f0d962874129870d0bf62d5c346929f2896083c52d93c72326234417382751106601c9d48b0884b31c041d487050832096428fc60716b90f5e28f870084b3106413783cd0e0209c4386873f07521704382832f07ea0f5c40b881910361f4c3d4881d0d9a20ec584865b16361a1c23b876b11a2220c4498259275120ee244893d0b111b3638283f504de0e943b086cd1612136cb9480c10802445ca938df68d9b0ea438286cd14b65efc58d46cd882e196c33486cf0d9a57a417f825b08ea512415181e7015220ec9d4493d97c62c6a20cc3cd0e0209c438683a90dd2196420c83f5273e1d9c2c188d1110609c4380870d269e0ea432c83a50ec2170437486d30da21b2ca3a892f125a2bfc57c893d08022924be080cb08ea22e42bc91dd041e45aa49ec6cf0d9a57a4b0595ef0b6a580a20cc3cd07ea09c4380870d269e0ea432c83a50ec21ba436986d10d9e1b2c9cf85830c0e2c145a0895b12be436cb07917726ce4654a4c918b08024f6c1cb838284e31c0438683a916aa09c427797d10dd20ea43808b5504e2467420c8883127a1964386873f0b821b3c36683cd141e) (ReplayFast.packedGroup 6 0x17242e79186a7f330dc2498d64a78f333413a8cd2a74b2d949c0d7ed15a534de6138ccd04ee3322680c5cf0b9a01d4b884c8f991e34dc19d8d009923324462381a719594db605a82a4a6bb090c908535983064f9a9a8c0c303354a469488b6493f311ec4fc53258c7a18d42de86b085f308ec07382f8a62701043228635054607fc07c8088a4d717242e78041048e49ac103444b8b961734294844aa33b46742e48b510b962d642fd8b62a33b1e1c8ce52b7ab420f22959c6d70dc6172c2e78383115a50b2953d4f719914a4e19d87ba8f2f190c31a8796a417173c2e6920a9773039c20c46798cf219f45dc526996b210dc58e525598f2140c68c52358c6a1b3c0c7875ea417535c91e51ef88de53aa8f2ca5d05da287a8f1c5530e75474636b86e305920b1c1c0519d96be17242e58b510bf22d628c9c5c90b9e0a348c3c247040d45eea968ccca2775f6c5b150f599fe17546b450f38c86172431a85cd08da41be257842c9be7336461b8cbd01c2051cbff41278012049a603c1152a5d301619c833b20dd2ffe08594a327492fee34792d897ef03ecb2c4bf588e249a22f5d241111217aa5f3d009203a09dc6e34be394a20bb45094bd7806208942244bbdad3e45ea5ddc6cb0da226625d1d1411d9e12e489d4b9389e64d325c7c47729212e36343981497031984c1b4b7d9baa37cc1b58de49333014402a8540932b26644ca803296f31ca419386e696d32b3458b859b2d7a2cd25b3c3f5278e45c48e841c987ee072249dc93b127e02225aac0552ad92b56325863b2f2929de339875e94e3055c9ed47b1a1ea3c942819100801b01ac3ce88350f62003421d4a6b8d121d9252fd21d0d8649521f0c67307c2097c9fc875e8ed7160497d462983423aca1dac58f09da5eec9e483b5119a18a43b54a3f88d2112a51ec7150b3a1daa35cc6b90ea11cb638b872c9463042c3a48643090a5bd2513c7492df615ea316c4e70e2a18b2512c691044a17ca1d4c4f909f618e41d44a21a91645c4bd949f98b2a15924f5c5c12ebd267e07883108f2f02dc25843b38f2e0eca4cbc6c30d6a1af436291868937197c2c0849a93235d4444093a88ecb1d944c886b9284d26468f786b30ec925de329875091b31ae41d94853865609a41e5482f88fa48523aecea12062069c7ca472d8d06478a392c75d0bb91c1604b80328e034d642b2460f8e925a9a28fc3f50b3e1daa28ed4292f3e57643a843d7821651fc095942122fd0ea6242963882170cbc37483a90e020f5c307871109ce151408587410a3e15fc40a9381118222ec427885910f2487430685090a161cc420a8107029217ecb7684e70b221474417843a876321bc9a08b5682171cb446c89770e02183c1eb851307521c1408588530bf62eda085c7010c1e0f5c2a2810b07521c141d886070e4a1dfc5dd4977944a042a46ccb110e5b1c0430783d70a8a139c388810b07521b4428f85fb0e4a166c39688590a3a181c218933111b21dfc5ff48d98efe2f9c5c4472d87521c0430783d70a8a147c39285fb02161b443968be707622c0a396c3a90e0217ec59f83a90a3e196437488c10e9e042c5eb83fb0752147c32c86e90e02183c1eb88c10e9e042c5eb83ef0d961a442fb85450bf61c9446c87eb0da2251c563940514260ffc86d89770d16032ca0082e72d525a14396498b9e46141c879493d9cd606fc7b548d982160ec45c048198c022b2a30ec6070bf62d4a1ebc93d0a3e042c40c83ff0e02183c1d486e91316264446c810b07fe1874085877f0b4a0ea430786d11682032c5f383d7160a5db420b858301aa3aea4c8c77f0c0e295a4c5c57f09d219645bc493d8e020ea4303893c92ef29245f38a50927b042c3bf8b168a3f042c38083a90e0a1dfc28f46cd8e861b3240cc10b0e021dfc1d4893d0b4a518440c860716a524f608587010752236630397f4916b199c25447a988f62c32396c3e52fc51c1e33a91e48d9b16540b6847b3072204443888b50d8e15a2307c60f0c3b1c0430383a88c1f2c9c3bf810a8a8f0f4c50f42718b8209c2275c6692bb910463a1965a87af1c1ca6697190d9909ceb4c840084b311fc254410b8e020ea4303825904e61ba419784eb0c3a2e4c5ef810b180e10445de42738a8e187437483a90e020964275893d07ae0cbc596810b8b02196439e860f0c1a170427484172ea25d3c46188c11176220c41c884f243a4ea439695a527c65d9428496b91132042c072808f0296236409287b90f52268405584bb04e6505249ec60f0bf618341978b8f13da27ac5ed88d9882e13a42be86592ea25d3c46188c11072213c39695a527c65d94284810b01ca052c975454787521c042fd82590a8e2ee427583a90e0217ec12c861d0a8e2e3c5ed84111809151e46c854704b22d1a2a3c68d0a8e1b2c34685f7253e13ac30e83d704b210444cf96c08a8f13ac30e83d70b060ea436582590e02162c2d0854708222e8a46cc2591659206e32584a88c3b18741d484eb04b22cb45a3857f102a22ec90e98048c3b1c041d485fb04b22d6412c87010d9618742f7868d0e0e5f6a30ec4eb0e020ea430382590e0e1b44a66861d10362f7a424c7112649206e9b291772bf62bd40b48a3f289629dc1f88aee8c3b1c1ca66861b88fe199c26d84a88a8f151438888488a2303c4163973a89d709643828b648823))))) (q (q (q (ReplayFast.packedGroup 6 0x461ca89c0ab011a5086add8c5ca6270b2498e51878dba37ce1378df282c3058466c86dd197a04d43da8d690b72501c6b34161997a058461b86dd026a4a04a8d826f230e34646f9c24b01fe1abc1894161997a37cc9898d1902c258e408281350f6a0494197833d29f633d20b0c1610dba03e401e81350fa2052c09f8d67193e11c48cd80fd1a0e092467a818f1a7e09d4a9253138dba00f408281350f6a092c9898125029604fc6b38c9f08e203f2989c5cf0b924ff467a833d2c7137ce66c8cbd0ef350bc0d08c5c8dbb04d43e880370dba341c02587c10ef23464117931319b2051ca1082a905663174a84951326261b7468387791a3208bc0259511006e30dc8c38df2aa271de468c86dd1a0e00dc02581350fa21f04117931319b2051ca1082b318ba0aa498754219aca1a7ca88930ca763124c05953138ef2346409a87d10dba341c3e087b525024c4c61b8181197a35a4a03967ca62702a48c394710165461e2e485cf04de09dca108cf48ef304d43e886dd1a0e1f04940877918ba4ec461b808d2a263364055826f230e4c4c67a55138ef231740d68d552a260db464f53b18ef231749d88189197a063c0d08cd8a763173c2e493fd19ea1de436e8d07026a1f443da863d0c8a34fc19e952504de4ec404b8cbd020a04940a3813f19b2327c5fb836d05c94ec632186350952597a3bcc1350fa21b7468387c10f6a013c98d8cf50ef233640a393b1007a02548fe8101281634fcaeec33d0249502e3218635052257729d8c6dd1a0e04d43e887c1263654443bc8cd9028e4a0461b940b04de4ec4a38d3f91ad1502e67a822d01e2092c18482a910014c6e027824b026a4a042e485cf008253ec10393fd065e09bc61b94412a3204fc65e8c07193d1de609a87d10dba341c67a8779186e4c4e9898d3f04f65492989cc37026a1f4436e8d070f824a040c18cbd1ad24fe4ab24779831e57bc3bc8d3e8f8335942e485cf01d6037c07280e91a32317461b8cd9031e4ff4af78d3f19ea1de613795248dbb0dac6aa8371193e0914908863d0c8a4c6c36e41358c7a191409a824506e20dac98d9211193e355436ec2e1035206d466c958d1979004ea3685e9002610f221ac5bd19b1085e2e585cd0d7504d6683804b0fb600dc36b863d0b9218d42e7813500a20db40ab84350ef24674b548233042e17a46b186dd0422076467a80411a5253ec124820706964d7c3c49313250a11ac6b286b11ace4ff40a58c3701ca1e6236ecd550dae18f43bc83f72339085e6aa85cb042e085415883f303b234645658cf528a64d4c8c34435886a051c0a58cd90b5e359a21ac36d1aaa1f6c01b85c90b9e10d411996a9100a1f040ec8cf5008253ec124820706964d4c69f940b18ba037406c86dca81701442e585cd180e32f41d38acb0bd2358c973c533089d1f06a38821118ba0aa406946dd986e4ff468c44358466035c02596a90f3104d6683804b0fb61f0401b86d70dc61b742e586cf193e0e2409f8103026a144ca898d19045e596c6b595f50102035cb4792e70f3231746b182b3086a502aafad6852bea31740d38cd8ad1f1b5c37186dd0b961b3c04080d701e64b9cb768798ad0b57d466c819f25fe32f2b2dc5130b96173428b851b1ace608c6b155f58b5e16cc6b38d6508c25ec2a89d51318ba576616491ceaa27069c0e08cd90b6a35aa98dc24b06d648441b882c71aaa327c0df8c5c900b012c11987988723012c0248d0706e2327a000d685041e000467a81d92a2608c41c5804b0dae1b8c1c296a90b7a3594b2d83912636201413795f5246d4c6e1c8972303d9000600082a90462012c2e485cf048e4ff4a298c37065e0e44402803501f60c443578d652a22039491b4001800205340a8967d19b100061c5820f000250b2400c04b26350006b7a8801007e08c40258051021a47f404580012bb24c6e67a951303b24c6aaecc5c90b9e4ff461b803525125762000c20f0dc61b5c1c583812d823364b4285bd1aca0e2c37185c90b9e1b3cb47832f000203a40728cd9186e4ff40c7835aadeb54442db948690030e2cb4c8800addb359422a8d62ad83036c0708c5d186e0b2404a80d7019d5aa6228948708b25a9e2258d62ad331b8c367919306ba514a400cc83029208c467a81d9067608443d18801071d5a3e118945319ea076410887a310025a3c66c965b2d32320c0a4838ead33514c67a968f19b2596c11881d904221e8c40091c9193e050cb428390ad1f3594074814d19ea0764a898231009608443d195110f1d4bae08192eaacb70cbca298cf50676596ab42c72f2cfb16ec6b340018462012c1c88801100a1e8c10880012cd7544491b565b866e320c0c68d3eac73063c69f55f581ca30dcaf780df18b957be32186352bbb12a4a0d55d9a30e09bc05555d781b6039c628536d8c8a18d49b655a58bf617e45ad556daada067c0d08c44ab1f09dc3f9556d992606cc6255537807e173c2e6809d021e00caa97c08f0fe554b68f28b5eaa4f52946b6549fa93e336aa7bc46508c635daa65c46d29d552962f48d0ca93f17a466553578cb21bc4ac79356a90f117c2328d66a8eb33d4a9b8d06a893172c2e68448a85311246b154279ac6175467b4c21986e30f42818c20a62718d432295210c7a022418395b526260a7aa00c24b2c49495692a8d22a56f191437192b6a30f) (ReplayFast.packedGroup 6 0x62c63887b72f524d2450194ea947f0cf44ffca7b15460f4c4ff4a03808617242e785cd00e6021c2378033040e330c0808cb10296140411c879e933b190c2e486350b9a41ba421ccad1086037c613808d09265b2c0564843808618d42e785cd0d9e10d40c48c930ebe210c4ce94d7038206fc6738cd50dae1b843bb85a90b5a14f2421c4351926061463980df0b9e173442194d7162215fc2c0933b2dfe133a421c5cb00a6527c4c947b78b92173421640cd8b92173406687af891210b2066c6e10c8605a42bc84550c8a1b8c0dc80cd079a0f24560816d1621033606f8093099e210c3d780cd055206ec0d988470f6e05a426486450dc647bc50183c91aa6327469d8d4b0802501c2d2955318fd280e32185c90c6a1734837818f19c2501c0c88c7293fb196437892169213172c8e048df8a022e5a400cd7b097235ca3bccd810ef2145428b8ca08ef335bc28d8ca4889705549ed443580a204543824391897a12fc6b640018002320c2258cbd072205fc66c4391886a35ac1c881af18b910d62258cbd0722317421a85af27fe33640d38c9e889710d42d6839118ba06ec6b543918722327c0278001190654dc40043918ef235940278001190610d46b4803f021a0e448fe8d6b0116025461b93f901ca02b43d6884b2a9a358c235844a8ef316dc21ac8df19b227f465e87790869200665e88df033e336221ac8df19b230dc07089fd033232f44848d67029e000464185cd034a10d40d081a31ad6327c62e8d55287247241b68379254a358c1ab8d2b1a0e0aa422b823f100127f648488df19b20004641813518ba06bc2d88d6a9213359c46f8cd91ad2000464185cb0b9a35942df846101d2242465e8135030a317461b93f92aea1eb442584cf097210d46b192e7193d242646f8cd90ef205a446f8cd91aca03a46b38461029e35a40008c83186e06649fc808f015a10d40d187a70f5a327c6aa87d310c6212c8e4955306f2135419783570a2651d4303854c91bf35a40008c830c861b8431a818b02fe15e42588cbd0b7a4fe42da8d6b0abe2bfa46ec6d70dc2014402a853c8f83013c9cb44358002320c0cf81a7197a04d462e4395821a47f21c8c10d2a9104d60279536801f172c2e68a3e8003000409a8d2b024208ec11b8d192d3233d2000c3911aca04d469581490002327c0818395186e10d4092800f01d64acc68c4435826a34ac2e485cf065e0cec19c8cf51a7e0a5410543958002327c08183911aca04d469581490b9203940078125065e0cec67a83632859003e02481351a56052401b966b0f7100061c88d65026a34ac0a4803700a20e5421a87b90002003c62e80470f324a043e08cf50676552c0928cbd02022374382c5cf0b9a00f438247c1872235940008037072a04d46958149001e31740238799250210d43dc80510b9e173402087c1065e04940808105006632f404b88dd986e51c4aba47c1826a0484b4c8d19008e34ac0a480370b92173c1b1820b1a0e09bca6e400f8722359400084350f720e5402881351a56052401b85c90b9e1f0468c800f19ea01046038cbd020a0494197833906c6082c69f8d0704de0a544028c3725021442007c4350f721f0468c83911aca00041ca8051026a34ac0a480370676552c0928cbd000a003c6038799007a1f4461b827703d91f0609a8d2b02425a6467a954b197a4744ad94001826a34ac0a480d701d6037c07280e91a32317461b8cd90002025468382c7019d10d61c88d650faa10d407580df0f82346462e8d070f93090c1639210886b00dc1c88d65072a04d46958149246e012c6838005026a34ac2e4843506c633d419d8908886b0cbc3dd439588a2118422a96a71acd0e4621a8391197a041409a8d2b072a0cbc09086e30d9e0d7c0a481250f6a1f1cb4c8d190dbb039c0e84395826a0e4465e81051a560e54bb34511811e038c0554395872232f409a8d2b047e052409080370b92172c2e785cd06760ce467a8d3f2d32082410582951a32021c1378c3701c6546428887a6872304d4695839119b20e5419c81831a7d0e5609a81210c861b8c31a85cf0b9a1b3c1ca8c370f9233d41af86dd1a7e545413d88df11ba535c6b484b1140628042be89fc8f930e4466c8395026a048432285c90c6a173cb4c87c90416060c15147c9826a1b8c09086cf06ba1b761c895ee872b0e440c08cd887230e4406d9420872304d4695814903a204d469587c9072233d436e832f07291b7609a8d2b02425a6468c823b029200dc2e485cb0b9e173410480870a230d4ca144395826a34ac090839119ea5a6468c823b0f921f1c3da8149006e049400281030f3a5aa464f43918f92200c3e387d10f6a052401b8237067604941ca8005001e1e7430681f0826b144468c813519b2039c0a383910dba00dc2db823d290e4a1a0b0c2a107d904d62888d1902c21b7409a92810306060469f8c3704f2038ca89451182c204d43da85c90b9e144461b803d012e4ff40c48cf51a7e0cf40c08cd9028e0494080810323fa014464f45118dba04d494095f50a2231740468df301551446afa91870dba058409a87b5009e4c6c04e8cf5047216f466c8147288204941378101020647f464f92a12d52144415488011a0d57d636e80ff02c2036497f8c5ca30f058419794fb19ea0cf469f918701c257be0c18cd8a30f1b740b081352502)) (q (ReplayFast.packedGroup 6 0xb84486839118ca31343db8a02872302c400080430b9218d42e785cd0722053ca918141194a043402880332f5210b21c8c0b1039e16fc00089090f020b841c8890d09a253dc02186d70dc2264c4218ceb047208f40298ced241653ac1b8808108ce0c4c29e88009087000448487811086011c94380b0908700e442189ff030a32c2501c14f0072280a517c04d00963422516caa31ae1134600089090f020b842684909810e53aa3c0c6430b92173c2e68207269210b2268c0b1121a1e04a7b800109a2314c626823f00724a1c3dbc04d1212317a268c7b7016224343c094f70002190c2e486350b9a264c2688a2d145e32c419b8cb7032241ba517d4f701621e0448687b7132628b4023818513fe6062516c0471a5e34cc6598cef0472061401c8799185e22ce94095768f03053c0a68d3089a3011c3db80b1121a1b3ca7b80010086190c32285c90c6a17344c984d1030e06143af82a50f0212bc214807308ce56844ff88b3140708e494348b399f633dc4598cf293ff00e401a8c289327068405848df8456484467544d1808e32cc2688cb1047e00e491b951c8f6f02c448694f70002190c2e486350b9e1edca9184af26925ea4a7594cd00e6021c1038993008e06844ff88df198a280c63848df8dc61b3c1af863500021edcbd4804323fa04043219349095e02c448695a103121d7caac94c911bd27fe63d818929f1264e37186cf06be1b5c39d8c6518ce314c6218c4d0a021cbc19d8aae921b03a4a9848df9886321463f8c89116712e44ff4843806e00e463a42e185c20002400c77f0b511ebe2e487af2b4a2c023d7c5c90b962e245c58607170902c600082e101611e0637185c90b9e1b3c1ad94eb010e081a170c2e129d517fe04a809d03351346661872f196503365f78bf10c0217ec5f640b1816203340008c6709a2310c36b86e10b7a16ec2da8c6312123194636853711be317a268d4cb121902c606680011896532c2688cc9047200e402780430c7a191431a85cb19ba118c3c091ef19c202c4666917b0d6217fc07587af2b8a324c08691fd012a34dc1508a3b06e2172431a85cd293e119cbd484288f5f03ac42385c90b9a1ebc26a40b18f02337402780430b9e173405880e5184e0254019810d25661e0402785cd0b9e010c66e80b101ca309c04a8033021a324c8f78ce10f9203c436b86e10b96092c8d5846719b6527c29e8519166502c62688cc90f92332c0ec80f10f0247bc670813519ba118c11c8039009e010c2e785cd0162309c04a8033021a324c0a2943e8f67335416495088163332c0258cad19ba118c6648239007217242e6808f01621e649409569085902c6656808f199647bc6708151028a333c649824b2356119ca4f87b309124724197834d016209ec66947b38b96338c2498b028f0333742318c730f02309c07287b3100205240a58ccf301a3382400c4d119921f2466581d9009608e401c85c90b9a1e649408801195a1ebcab248018f92332c078809d287d1ece66e8781184e0394639846309a2332411c804f008618f4322863522f61ac469b82a111e206546038c93027e17242e687af23951e0663987810296210a3c0c04f0b9a173c0218095006604046398cdd09a2332411c86e30b92264c0758ccd0f92332c0ec95090552267460388b30f0204943d987a328da20023c0cc7319920cbc19e94e119a6092c42a815705220e8c3c083ec933b33243e48ccb03b2040404a80ed18e61b84371811f031250c466987b32bb9264e2e685c9085a13446648239007233742318993246e21943ce8847091247bc6718c7308c617242e58ce10a0213545e8854e932717240268801a99a336a268d4cb09a22004b4c85ff108747bc67045ff999e1b5c36785430e5e1cec2ff480189a2333ca6586d70b92173c36791ef026a338439d872f0bfe4ff48c981988bff18f431a917b0d622d6a268d4cb0b92173c12482070723190c9a487b685c350bc87940cd8002172c06691c105c253ac23683910b6a2002170c5cb2382336c25c8842819b00042e580cd05c2470466d42e18002532c000890d05c2191437185c90b962424642899d0f6e12240c080c1031e48d465f8d43079217fc2688bb715960f4c51745ff976228b41e98ae089a300dc23180df008e17e42ff84d1029635bc0dd85af1ae50b862e591c11ad9033600080cd1086532c170890d83162672170d4cb08b210c431e80c50c8a172c4c98d5905c22434a938d0d05ca0adc533490d86e206fc65142e19ab2322401b84590c7a031402386450b9234bc11f8149121a347c1708bf9056a003498685f914c924366978c8900861b5c37185c90b961b3cb4c8cfb06be0cec54f8a9d121a52942fd824315421cec237927e9327322437185cb0b9e1b3c62e88ad2a4e264c697969919f60d7c19d8a9e9327172c4c98c890086229c2378d7719062e6262ec047018a347c5fc823d18ba47bc6bb8c83186e0db46514c838a0235e262ec23d006e34bc0a4806b10d216ec6bc8d770a0255aa61bc13f2ff92e5e0dd85b31881210ea658cdc819b033467180cd10860002551cd7d0a32329a53dc3d30ead28fe273850e908713244ce86430c8a1b8c2e485cf0d9e060491a818f03160f246a78c8d0f6e4d24a1185c90b9e082c51f8cfe819b190c21884c908aa037c02380010c6a0334421899d0302) (ReplayFast.packedGroup 6 0xf4455f44b1952e15fc54a42178252018c0c58095030a32b4032956d0b9e17249fe80010826062c95386e3030a19140c883c919a618d4367875f0b961f243e08217293e04ac5658ab507a23032032c12900c6061404a818b0dc619140c883c90c6a1b3c3af8ce30002333406e80eb189633743e0812b00ca13fc2db8ce080cb334c322863500ca0a7c66493c7140228cc1e88a0680cb1b5c37185c92a160d8c1c24063825202540008063030206246398ce30a0e019466680dd285e312a032c09519a631cc094800108261b8c2e485cf0d9e4ff466483610f6d018e09480950dc21b8c08f87c1104e1b84371811f00c604a403280df0b722432032c6e30c8a063c1e486e10c8615e43e085c90b9e310c03293fd18a216e45fc406580021f046338507031e315c91a803d0dc6173c2e686cf231a243c6264063825200f400086430dc2191437185c90b9e1734367806527fa018c3e7811f111e063c91a918d0af20f242588c651886319c62b8c4d0a06243e19e890f14fa2a9c558803307a6160405a80b7144512c6371812900ca018c3e7888f031e1b3c2e785c927fa463400080df121a12c46458cfd1a9635f42ea833d29dd24360d98cc08963173c09485c927fa00041ff800f0962323463a950709fe511a258c0010826172428184b11a8633dca1395168963040c258488f812a209eab68cac8f9f173c2e493fd0002104c36780950dc606040c48ce118e6332466983610a061ede19e92a71551018e2e781290b924ff404a806100c61b8437187c1023e06044ce4065812a01946668ce118e603ac0818cdd042e336c258c5190f6d019609486e10dc6060408f87c100ca1f3c632851909611f3e28980df01ba347c691800f0a32346a258cc5118be223c5fc406580ca12c406e8c4302061edc63247c1807a173c2e687c08f6f01940008503234d12c600084131a4631e492a84ad8206469a1ffc6d70dc2209c29e41298252038c06c80e5012a000420986430c6a172c1ff87b7095a16e400785ab1926312c6668cdb19c6339c3e4851b092a527c2588b7a895b039404a84ac8f6f12b436b86e10b56085c2a044ad8b7633721ffc12901ca025436b86e107fe14f429d82170b6a33721ffc12901c6036404a80010f9e12b448689930f6e324c2d9877907fe329a4c9c0010b9633846328d230b661f243bc8d7d281212545bd490d8002104c456c6430c6a12c23dbc0e301b202540308065000217242e585bd1896333466d87c908061464a4f843d16f62fac416841710be1522256c7cf0252039400084130c8618d42568ca31ada35dc28c8d77000235e41ffc49509fe2dba094c095184e04a461c87b71876037c1ff8c1e8f6f16e444743ff984604a461c83ff012a309c2dd80010826310461186d70dc230f429d8517036e309409a8c210f6d0ffe04a8c2701ae16cc61d80df183e4bfc1ff8c24911f003c413c46929e11f3e2e585cd089d1346235844887ff035c0da81b3186a307c10b8c3b01a603ac1648c2c8253308c09480d7036e070461292ff183d04a609480010806308c04a8c2700c2104c62083ff187616bc61f8c21187a123428c882687ff310404a85b3184d04a66118095184e04a428d851907fe3102094c0010806308c0948c3b01be307c09a8c2509a206dc62044d1812a309c0308001187e568c1ffc5af187904a604a8c270252307c0bf8b97184904a604a8c2708621b5c37086e30d9e04d461285b3188215045138001187e16e42af8c3d09fe2f0a04ac0e101b60254a878c1f0252308cadd819f184904a607080950252543c06d8c1f0f9230ac10b8c390bd213440278c0707fd134600085c90b9601043e789d887ff0254070812901b6307c3e48c2b2a1e085c61c85e90c8a1b8c2e58c2509a230cc1e48acb074e0ffc61a47cf8baa30a2268c09501c204a406d8c1f0f9230aca878217187217a400085c90b96464c61485d516910ffe16492a4812b04a407480d70002104c1ff890d2816013c04a87c91a8e34343e7888f198213440d18d58911f173c2e493fd19f6000420986430c6a4c54644952504de12a406147cf81d20ffc2e781290b924ff467d890d0f9234340ec80950f9e018c06b943087ff173c09480db0b96264c1ff88ad18b6223c21a81a3188d223e62d81a918890ffe06d899313b6085c62f80010252173c2e493fd189a1754032806301ae313c2f489ff07fe185c44786af0fa2500413795c287ff092c31e86450e561abca00831126be0b941ff878893ff319436b85c90b961b3c39d8c530e5e302a4edc0db1326085c62f80010252173c2e493fd189a175401e80d70b9611c451d8a03189e17a44ed89fe947711c400080db1326085c62f84030252173c2e493fd189a175401e806501ae172c02881590112090c62785e9175628bc41496e90912138c2d5877f106631b48ce8599087928be0ec80632a85280e02989ffa4ce4aca4c9c095247e04a2268c2c9019d04a6268942f2bad049eaac92810f6a049c05640b182521ed4aac4001800247bc05849098b92173c68193fd19d5210e0789312900328bc1b894f48f6f17242e58bc7178a53cc5e585f90f0e2f223c0c5c90b96181c30089da872b01441ca44cf88c2133c937854881630004a6580b089a3039c0708c2c8723053c0a08ca485c314648e240b181620004a7b89090f02))) (q (q (ReplayFast.packedGroup 6 0x178c47486530eca251c4be890312aa2382481c8e90ca6251c48188f71239240e03b8675128e25f44748653007a01040218903122a0f34b4148f787a224523b2c8e90ca619ec00c892511ee0f4c12983f50ec9249603b85e311d2010402192bf12fa240caf196b71249178e37486f30de2178c4d4493b803201d401e804100f219d412f8311054101de4a383f7125a01dc03a807900f6263446687912ea224ea4c6c8e925622e724bec8e90ca624341e6891d122b0fcc48a4955a4f64b0248ac25714d5243e1e9876491d326344ad801911d2243c95489151176461447c891d12aa241a487c6f30032258c47c891d0e1a4afc1f988e52e8e23348b793bf120e0f9448648e98f0e23a448683d9079a1bcc00c896311f2239438686890cc20fdc99f48e9864a258c483897d2ea245b4472890f04be54841e688e892fb1c3400c88f9117645544bf48e9aea24eec2bf92b912fa5d4c474495587e64efa4a3c01911f12456ba892b91259243e333866911d123c61ef967a91035a6c44c47cf882e160c440401980324aa43e745e38082010c33685e28f9f00640208043120e23c43e7894f0dfe17823e7c7cf122a25aa3e7c8e5132601dc03a807900f60f5495d88bb22aa1f3c48749158f060062478c019132600f400d804104b64abc4ad8947129e24544968675284a0a841e682e711e2194433d803d00864aec46188912c561a824a3c041008626e248ad2af12b62454478c8f112d524564c68a47126522069c5888122d124463c889109227012461b4911a2da241a00cc99300ee01d403c807b0f9e006445d9155121f4904a25895480330064487866112c61bac3a883cd2b122434501490f91ca4abc4ad89630082010c48786070bbe253a487c9630cde23ce303894e90cf19ec32994ac803325ac00c892d131e258c95c83358c0e256a00cc96b131a01e403b807500f61f3c4c08019121e219c4a3894f00f201dc03a807b0f9e2264437884f09d21bb44c9870d0e7e170444285fb2eca22ac19a944b1225219e4c089df122a274444281eb11e223ca00cc90f00f201dc03a807b0f9e260400c89110b4204ec2ad944b10ce1e14244807500f6138c511486780f6260403b855b0f0a258c503854510cd288e01f803d1446289c24a84ff1b59289e03d801d088e00fc0218f371e663b6c28c8866944700f402185070a0237f4249912492232604513807700f20e8c511803f0082010c83f8f45225e43ac20b833b1221288e01e80431466141c6ff912d0926288a519c03f007a010c79c84951b61289e01f8043144e13fc2808f38944f00fc0218f450a0644ba511c5b70b5a44a2503c03d0086450c89585b11c19280e8b6875107a6240a3dfc0490f7d1d56329875493ff197c98849db837606cc7b749d99cde06dc71649d7a0020cf481049bd9f924fcc7b1499393261df44b949b98dfe4dba4cfc14d1e31264e4b9899312c5267621b91da93271dfc4ad944b0c0225524c7c981129d263603d807700f201d449d4867937a26e42fc89c08f9f1f3c04492b110cd1b2618b86fb0b06197c36449878e52042c18e860e8d930f4436483ae93031c0cb8a490f87d22432478c3eb11e12436085831d294523c612d86732a41219e2c5967712e51f3e2c5967710ce268c2c5967710ce1f3a476c053009e192c31f82e490cf219c447c59d0b3e2632433c05500a2162c394854109e620ee2cb859f131d1f3e02a80510b1616542cd89d71392128e39491d4870f55d425c96ca85a3012c0238f7d1c8a0b441c3888f1b7a219c41d86670cda46947ba890d1f1209dc47888ed0f9e17547de84a31f612436078975490770b44a31890d0cca20ec4878fbd00963df443382d1121a19948d28f75111e36f424785d51301243e0258f7d10ce0b444868665234a3dd44478dbd28c611a435697cf1f123ec413b85d511d924360238e4528c624347de80f3236524363e7888f1b7a261c2498fc290cf223c6de82d128c619d4334890d08d2219c7de87cf130d2436168866f0cd219d40238e4528c65f3c7d8890d1f7a03cc271490d85a219a433a888f1b7a1f3c2478986911f0e1c02395091c89219e23484671f7a123c7d8438780963df40238e45058e3e24168863928c632ac65483872bd2199c33291a528363dd46de827711da175441dcfb1104f119cbe74387a8c6012c7be80471c8a0b1c7c482a905a218ec319800300b632ac654895d0d3e3ef4079846909c60e1c33a866d1b7a4694ac78f7485a3011c722804b1efa518c6558ca9104e020441d82d105ae1934a2592dc9077011c722882701e63ef4078807f0102012c7be946317ae08a42f68866904f011c722804b1efa518c655882710751f3e3e7869f1f11219e7c486b10d3e257241dc0cf005600a404f80a123525b4c2244827808e39140258f7d195632a4adf80d08f9f1a640258f7d008e39141638243133d1ede52e87b387ea2912258c6611075085e11d8bb8825304a489484b9224504a625f84bd2241018e04a80010dc21b8c2e485cf0d9e04a40318c93031606040c78ca718de047c64e85070f82311406e8c9927fa32548c685d52a2d0196397886680c704a404a80010826190c37086450dc618d43678063031606140c88cad19c61d7c2bc8cd30792019410b8cdd0952037c2468c4b0f8204ac2588adb074e1eca258ccd30962) (ReplayFast.packedGroup 6 0x58c2628c71b2d49127601a803b08f2160424e4c4d8afe3132627c039006e0f44bc14c4d89d25ae23eac035007659822ebc6f10bad144655f83d114fd0e56071822f25121442092d525067a1f543dc8124802f005c1ca4bf5802e2fd2603c017180d312e00b95a0988f005c95b4c45802e482a518c01714612d5600b8b54977b005c5de4c43802e5aca620c017268522de00b88b69873005cbd24c37802e5a7a61ac0172c0130ce00b92e4985f005cb574c2d802e5b22612c0172ded308e00b96c2983f005c8734445802e1112600c0172c192ffe00b963c97f3005c8c54bf1802e580a5f7c0172be52fb600b928481fb005c07e4beb802e49325e8c017297d2f2e00b95bc9793005c9284bc3802e4da25dcc01729ad2e6600b94e6972f005ca534b8b802e51f25c4c01724112e0600b939c96fb005ca014b7b802e4b8a5bcc01722a52dd600b920296df005c9664557802e155a453c017114d2d2600b914e95c3005c9034adb802e47f256cc01722992b5600b919a8067005c0194089802e0222170c14505c1238656a88e1217a123c85b48e1892a238256acddf1bba12346ec4ab5891e36ea553c0a5090d222639688892f652826504897695471a543488228899f051428c84b9099d241e0d7890691b3198446c407581c201d2550c31f17fd2a7e39e8b80876b1c541da4a9d8cb647da54bc6f315b11886310983c87af00b41eb4a958e8260e21a0c6f5068128d63798a34855f132c15747b387ee1eca53dc66114f529f62e78b788a3f1a1c28f4a6d8dda4e42535c6f72ec92546379895094cb042c8c74125827e049203dc31f00f528ee116956e905f17344174a338cf629b220fc667083d289e19497009447042cb8e4a0782164dd2501c10b24d927be085947e93bf042ca47435b82160d6a1b0c10b06c10d76085835c8e13042c38442d180920b423cac7410f2918ae1f8862a82e319b40b849d18e2a4ce2463c6f3118d273e3a091de9383042c8c649b98e7a5b7a4d4c73f2f99264e1fb97a6931f1bd4aed498d8e825b6a34dc7410d3526061f2960e86ab00ec1aa497d96ea00024b9c6552d590496081812492d71e448b7831728ee18841d6485b89da148c9d0883f10b5258e1c48381023258220bdc3dd2b1105e600b817b0c7e05e24adc6fd0ebd25560d08e42929f0f8ca6c4947835a06fc7b449339b8e413c2479044925b0f74a6c4927829e0534398491d9b6e124c7d5490780aa01440d389039f6e12e47de48f9835a06a472248f580aa013c8288e6f0972412a479d34d296e5264a99925708d211ac25581810b7d236612983d311b21d42478c3750dcd0d7e085835e91df055ca9c87d6802b012c00a821291d317542818aa8871f052419d838e91cb08d4158956e917b116c01d80e9029a1e6244bc4030a0e555a3d2c39d283d178e38e873a88230dfc9db8382867f1c343898c00866b1bac37a88bc8647444475884b9222d0c3633e883f09964cd2157c4770cfa1302156c2b50566424a155ce8f1d060ac4758407b82160f641ad407981ba038c6ce407782160c8c1b040758f4a546a021c3f90d1e099416e4041802e462c9a4403f802e014494b403d8de615fc983962680374df494a9646803300ac240966f2f51005e00b8963003201dc19a4017a552005a00cc0170216010402185e1129d005e2f1896b002e24b400d88e5003223e44838903123a578c4a7401b803201d403c8077062200f4020867515aa0a8200bc933128e005c00d401d897e42e200bc077002e132c4ad401780ea01dc00c8079003a0c3403d848909c6005c0678907007a00fc47982770556366201fc66304a201d403b801900f20074186868b08ee01ec24484e3120e178c01f80411a423c3482f8d1d067e0cf444b94151142230c350875113dd006e00e80770bc623bc00d88f4855700fc01e80411b5637346ee833b056a0acc5be401d91d2241c03b85e3055e27bc37a82ab055a0fbc065801d0b4a168c4e092ef139d007603a807b00ee122427188e9002e0064067803d003a010ca3084490252123c6cf84b71b2d0ab615780770bc627bc32f89072bc2249c03a801900ee01e418888f0855701dc2f182af13de197c48386f50e7a1a2c03a807b0912138c47480170032033c03c80cb18c20aac97d88c311765b7c2088311124e3a2c1fd82ad1d5923ce03b807500f6122427180170032033c02080cb1ce90abe479801b8996195403a807b00ee12242718907007e0104021873d0dea006c3a8874f055e125483a833d1e690abe01f803d008236ac19e8dcc855700f40218eb7092a366200dc4cb0caa1a2c23b807500f601dc24484e311d2005c00c80cf120e006c03c88c3117620fc44886a1055e130c63084312eea4cc415582291d010abe2658655007e010415a82af05665dd46858d57190e33e41b5833b1a5924ee17695ec924b194cbab491d80ee256a48ac1ad037e3d72488c33b1ffd01de03b877f12e5243639183fb253923ce2f1896a91d301dc4b9412982523adc75e84b71d69178e03b877b12e501de2f1878312c601dc2f1898111e6256a470c49321691d96085917e80ef01dc3c2896a8bc725ac03bc9470bc601dc1ed890c80ef01dc474867b0eca0bb447049038082010cb5b48e18ca600f402184ab09921a8448888a08ecb23a434c80770bc624ec47245e380ee)) (q (ReplayFast.packedGroup 6 0x38fc4a38fa29c4b03a423192869bbf3fd40d58f529a1701246ef4cd381ce342a4edc0e919a526f64de89db1c8e06fc7a34e139c263bd2697cd2f1a15387e07480db1d310f061e08bf102f9359e0a38d669b7f36fc6b581af1f1134be0758d2e9bf71a7c6fd4e15ab5a00ca13ac2751429384e34f8eec9b23132434f8d909c1b1a7c8094dfd82e600ca6f9d19f12263da26efc04d00963dea6eec04b008e38c26e8c23920cd373602982430111275e4eb83390676400a6e3ce95035238d26dfce331ad606a43bb8e869a6336fc6984d03847e340a4cfccb3133d358e0a48147027e3d7a45ec1a7035a22f47c54d559aaa1ddc6b14dbf9b7e06840cf8e129b7f3b4c0d98e1699b3276c66c81ad035238aa6dbc0e51b6d36ee70380df1b3536de06c8e249b43368407080e91bb936866df80e52031355e6ab8e5d01b236fa6cccd991b1a36826b9cd731cd1363607280df1b1936866e280d91cd1366607080e901b63662009c4590025364680c8f5d08c6244a6c0cf69038241426b4cd692c9535ce4a390389ad7069c0d58e909ad3347c70981ab1c51359e0a681411dad3596252819681db013c07680889ac727645214d0ba81e50347454cf99a1633e47094d599cba3d740e0901e9aaf038406d8d909aab276c5214d4783a6075404446378c6e191c2574a7b94f6282a6a1c2ed14b134fe77a8edd034e389269dc8fd05da239a699c5bb0339346e0a38d1a9a63385477181a71da1099e13392ed05bd34be06e8e688c47188c50584cb1419188e34c82ed0c4629ea233c05508ce0222696c1a71ea534ae0238e3c9a4703740718d8c85c301241704d21942a0bb45294d1f835e069c7704d1d834e36f268dc14b027e3daa68cc141029e3b7a685c1a7035a3b62684c9571a0f18044b340b1828e02c2681c4652a3d33e60d48e1e99ef19bc2ed48f1a392042c4784cf5847a08fc119908099df08cc11f900c971702345c54ced86720cf483148bd808e36d47d08fa3011a08fcab392811179339e11f96e498670c946194cdba14e1a7c8724cd99e9a3f240d38e4c93b7276c0dc81a3036a38b24edc9bd0342067c71c48f18a4a23c24ecc01113b6067c0d28e44802300444ed89d88023391c7a381c11fa900269478503001200445c54cd58926123c75d489584ae2252669c0db1d451ae6276931730050eb61e982530cc21ae41d64ccf8216172c393948c999b096c665c5c90cde1932664c597199215fc27491512776233445d8769243a4f62664c5970afe0fd41fb93bb117648748ff925902d2292c9f38ac0998715fcb7391d32609243e129890e8693042c1a44bf5809e2fd2660c247051a0c4a65fc465047e1cbcabe4cbd8512077e0ef820486a708fc01b814906a532ce0a5814f02a23bba658c027019d004e3d1882d002532b608b94a899571464081854a9953042c9b549db8342276a650c7ed27ad290e7248fc5034e3d22500ca0105da290a454d07121aa0cec7974857886e22a442b91da993f04c4961819f034e395a64cd043092a371264ace69201e0acc80c4c939fc63ba419d8fd6990f11842a74c85990a36ac0748da0990b03940708ef49907320c6428c8706763d042498f44990f43ac24990e4990b41ec249907e990736c46f5833b1ba131e6028805306fd31d68b88b9c8def1bdc37d8ab698e7032c42048e9867a23a241dc83b05c531c6811900506763bca637c14902a23d0a636cf57034e3962632c10b063e0f74acc4c63a0d2431c19d8f1c98c305dc5a483ca840f0c841034c5f82d21b2262ec23b250d28c62418a30912b19fc44a462d8df60c5c31649e78d2609941fc822727ce587404e82e48bef17dc4f34c5b98b62c842c08afa98b715fc2c18afe94eb1a0433d8a74989f0974ac84c4d881210aa089c579022604ba4b5c1052525122e32a88910916224a313c3d112d5188e2658a4a8ac3189c31185609717559c247945c94f72c141768a48947f014c0ee8bf082f309949f383f911da05e24b8c5c90dfe1b9a4a9c66f2b81250618e835a92730fcc9fa4827904e0b34b8c85369257231c2c98b58918f165458a88c70b2a1dec58d48c78b161a44a59946112560fbcafc85cb2cee1c8c2c8859502da2c3c525877d0efe095c58c8b170dd619fc32995e11502277c58684f709ea15fc4638aef2e9e5e5c1e68a0d15f2230c33a80c105720b9c5c5492b8b2a2b0248dc50b0e620486090838b06b9241612096c491c704b41af40998132030a46bc21f2e8921463a097fa8963316c4b084b112721bcc2bf8c4d109e23043c3979712b1127632f849c8baf19642eb47ff8d02202a3ead7eb0b7d12c64b08c5b12a612c446b8939128a1bcc3ff890510a2246c5e18931079a1f5462f892a90a31bcc1e88c4f0ffa23049dd47ff91ae308c48d87ff12821c6c27985a123ba57f451847ff8de61cf42e18039007600dc38b84e7147e2144426884f11061e84460831514f6238c1cd930b2f8e2532258c9530b86317446b8939128a1bcc2c1892b2932250438b84e718be246c3ff89050efa310c4b888e30d0212c23ffc73d189e0c5c3ff4c5fa932250438b88d702ee30b4498967311c61a0c2cd94af12e131761e688d7127225142c18bc31256246c1e883d3120a310c47147d58cbe1f548fc875698b725a43c18960893300d401d84770caa132c24c4c538222) (q (ReplayFast.packedGroup 6 0xb3c3be85ad001a4cc499986910e3e58b422381652bfa3c046ef400d859e02943be90030d32101c18983c30b7616b42068359001a475c0b29677021602249918c0b1a86181c690400d859e103404b8189014a1df480183590d32101c18983c30b7616dc2d68747090e0f043ba96771e0200347eb829b19a630dc1c2900f29da232c01684a11dfe3c3412c866d052d121e3be87470d961b6c36b876d06ba2e4433685dd2d7632f4250440d8efa400c20383c30b76067420691d702ca0d2c085808908de10462f08b90881b16ec052877d080e0b3c2d68723033a1dec1e083bb07da0c741c2900f03ba0d7a1e0d67708210b3e2dd81950b7616b434c877d285e02948018407062616dc6aa400da2f634bc6c884a12a660b3c0064359812e030a14dc26d064e604200ec01d1d150a6631a86430951081e1ae820706b10a4e15b9086814b0a4c06080a485171b8c3708eb485132f241ae40a58efa16dc14980a502be156c999846f172206142d685bb0cde4e3c2ef91c9051e50bc6aa40a58efa101c14587750ee202940b291d72c5a180a052c2930efa0a6c04b828b0ee21dec2d683c30e8e02943848b910b964cc408e955b006210341e086e6814b0a6c14587750efa16b414980a50e8e1a64337938f090e2b841448d67053222f2243d5d3050a5afc6298cca85333d2425285c90526025c2d6942f078602943a38ae1053207ec5518c1f2446121a570c66f2d7e0a7cb45825f1fad2a8e2d685bb2a7616dc20380a503f608a40068dbf0d3e34fc19c8ede917b2a2c3008a8e853716ec14d428b8efa16b420394610516180c8eb428b8efa16b42dd8407014a065c25294612cee3b42006ccf52a76358c7098d2f001a118cb2a803706720a2a14dc0a5032d0a4e3be829302be156c99980a50536043c0978603a71e2e4214dc5bb03310a4e0528d328517384c73a804925d50a0e1628310814b02942e585c90efa2e42052c28b030e06242d686990efa16dc14583c3014a12ac23782832cee3fd2141c4ab1e6611f4215867528ce1d1c15085d903f62b84391811c814b1df42d68699014a3fd41419693058a5182141c77d014a0a3434c8ff505261d1c14186950c9a314cb5f8b90814b1df420383e523ae0f7c14590030b5a16ec2db80e3053602946d08fd72d7e0a5e30184a51ac636447c682968c07556c9984297894a3d2497f8603250e0a1e0248d2a814b0a2c25280a505360f943be84070786400c2d685bb0b6e1d1c14b82871e8e2a8c34a8775263a2e646ee80e31ac6364467a9001117a31c25ccd5011731029632586391ace0a2c1ef8ef50efa0f0c2d680a517e207ec5c840a5814a121a807d67729c940066d08e249b23384c7278d910a0e405c34f904298a711bcb1b4407810e40021e1c07300de156a14dc28b0b5a11bc9a584272c6e15cc1ef8dde8517314c0608c5305360a2c14a877d080e0f0c38f8b908787101c3be900f0eea404c042877d07862e42809d62d1721403e3be85ad28c22e42203c77d0b761d1c2ef846f084e156c203815919961dd4805d42f1379400e040807d0ab5314e3be877b0b7616dc62990030e1219bca3384ab084a17642ad82a102be0a42801c77b0efa314c384866f0b5a1b442ba810b0b761d1c0ca815f239204bc2ad8027010211bc2ef828720061dd4970864ca00b33d4685879c9b8b00ec01a8dc4a00716ec06889bca003020c2ad4c538efa314c38f85bb032a057c2ad846f29a62e42629c5bb0e8e0f9462981949fff327c7aa4ff5a89e4fa42ad4fd7abfa377a638cc711d912a8e0ee8aa29f8b41048e54fa181ca472a7ccc29325693e3611f823d0472416a727ce4f209d3dfe7b6903d036a3f4a156c2ad05553dee1ab82a09eeb18d432282a49ea718e49bf4f4f8c665dca5c2c6070c022e126b3d3330785358e6b38d629e9311ac2264f47850e4dc279bc46f08510f0e3a3969326620f0c8d44f338cea12ba790c0a101a9294e3038a529a87350c50d46798cf619e278cc3d514153c3678083852cee05f401482289e030fec9f84299853255c277ac6392dad3ba656585f915913b8e22f845922413b5e05a83ec992b4b2c58d400d9cfe384c64a9029209239a476e8d2f201e00dc0a484590bd200324ebc9d71dd63bbc19b8ef09cb7396c76b8f21067641b2770c33b21c50a460ca8291032d2446776891120253b768288e69097e412272dced706720cdc7804c71836206bc7564c159e1a428c19d905e982331c480581c5255a396a606cc11182a303276bd0651e2e0cf48644e7f809a012c0238e7e9d03514c123828d267a1b9a6d4c0291db935566aa80109b4300dc01d80351b51038e6d080e29bf706a40d38eac9a5701346954d639ac63b4c0a18eee97233a045c88b4c9bb33b5c0a0814d0d3e3dfa6e2cdfb1bb136860738da081c7368407580e31b89121e6ef84869b4700dc01c80351b45377e015966c9aab355434f8dde9a6f4a9c69b8a149dbf593c7cc4c0b9b7e3562301c6090c22180c6054dd19da63bcc0df8e1699b308fc6e849bd99b226f276ec02d02f936066c08e689db300dc01d8f34903718ec40d4ed7828205347c64ed18e46104275ac11f15b53a0630394fe9bbf377c0cf81a51f7939d634f8f5c9c9f1a7c80e4d919b22384a6eec0491bb938d672781a71e9d37ce0d78e2a9b2346bc6c88df2928f) (ReplayFast.packedGroup 6 0x2e5c2bc4345a05a3be419d9008840f081c1a2820c8c3b2e445a5861d16b541e61248204a0eb3cfc871833921f93e4e59c8ac507a22a126efcf9316550a265038ddf0511416e82d8feb036a3912666cccd04b653a2837c23b0fe541a636786d70e753f9e3db8fea9fa33f9c72f4f279e4e3f4481d506588da4d2a7e8cf271fa206e4735506380a22dba82fd0550346447282dc1b91fd5414631c863f0d613fae7598feb03663ea2768c6671da1400638e9012857f0c741ae426d83c60afc1364fff9ffe446a49ed001127941261fa8abe9bb3376420050458d5e4fa2820c04b008e3a1281ccf4f2b69408631d86410d613f9e7e381b920453d4639a873702ae55820f9c1f303c93c9e7938fe703423aba793c1a3035a395268fcd1f1c5134766e48d1d1b3d262e7598fa9034e40fa3d8c98b0f613c7e88291030a023c9a052cf51014a5caa4c5c98b09fe140478f501b885e10b4043953e894f129c8844f8f828a05447af46df829a05047c746d58daa1b7c1c14d9d81c2036c6ce501788b244c2809c10b2919403e1938384a017402c07380db1d19402e80d80dd1cd540060d481ad1c813ffe76581ad20a5340e0a88d029ff703e41ac4f6b82863daa378c6f30de21bd45544ff5834e3a7275ac6611d69088e11182de9fdb1bac9e64fd78cf65e1c2b4454b8a2e152a7e7ca15082e282a7e6c31d07364ed438e97849f97069c7624f93941e0f4c5614f8d84c6272a1d6c8cd22de1e441d64f8984ba00ca3ebc7d70bc53e0e07c80989f0311ec43697b49eff2a1c1ea8a129efb3cc486b833b20e53db673781bf1edd3d763518f5c9877000424a848d18753da60008413018222b27b3cfc32dba3fea7aec6a90c9938566d48ddf022a38521d9c66104a60eca799cf331efd3d467a881a9034e3ac27a8cfa7035a390a799cf330352067c7f44f339eaa068c7d34f1b99b21eac67a447188de11c2788c45f00013c361f8898e95631bbc3768ab09e072c9c5a5841716093c0646687689dff2324acb4ef59d9e06847fd4303838a39b2180c30106060222771c305060e0222770c3f515a13b7e39f8713263e4902768d4550d6124e68b889389d6b196450a4e518d0e198c129948b2782232435e92f2858703c496d82c28c5318a40d68e508c5318a47f54e8b85225a52733c4bd096e399a435c65310d539460d18e589bb30b04165864c97d359446ec8fc3034e3b3a3aac65317d21d526f9c1bb1cc531b66368e671ece06cc7e64c6d98da39440d38f5098db06840cf8e3c802327640088c6d035637ca66bcfed033e3eaa65dc239047e33d41b1905a995f32ec6748caf037a335a73bcc370705282633d8a08803302dc00c49638dca258a1c3c455070d31061f28c409ceb56acb2a428381ca4ec2121c2430505267e0a3899e93b305a44ec4e698e825c0a71ac5952f4538ce07d949a912f164cbdb438f846e0e3a229c453112d217638b885c87af0f6c1eb4e2388c63b8a706c7231e0134660a38d189b1b03a46c641ef845a07ba628c55318a1301e0278c06857319fc15c47258e061c92705c73f25ed30061fc8c008f2b1a2c3ca438781ca0e1a5f5c64b17d5331e0d48f829977331c0d281b11975331e6b081a3198d378e0d781b11d612bce56585f915e524567c089151c6606a472e43af87ea0eba6ecc1ab035e390a6e2d16320ad370e0d281af1cad36fe14a81e48f6f1edc3d983f115a531d66df90b2875f31d41d74dbface240526c8c04d008e3b026c0d0a5067641826b5c3eb28350ef63a583bc9acf3edc2f48f7c9ac703747364d599d3a0cec73b4d57a5b615da697c4b7097a388a5c3c0db01ce3a3a5c2cd2f22823844247912e89432e145c342d38826000416c82d3094135560a681411f252e6688c869f216524ce5cc89329a67378c249849521b134be6978dff091a382a697c493092a44a2696c7ab267a0e0264cd01f0d3e41425cccb99193134ae706902885f70bf417d80889a47037c06c8e0a9a4303a406d8ec899a73c4434f8f40999742ac34f90fe997b0c841ad4c9f9e4a3c6c19b8f029923051c78d4c71806e4af244fc89f0d41316e32886571429081e103820c859f316c16781a503563d5262dcfd31eda06dc82b4b87aa522e1a605cc0b2265300e98e8194976f2edc23d8c02983330646ac495592aa355a60ccd6b18323e22605c4bf1d8d11c623884aa9733124c2468dc289fb57dc27e4ae1881213f2551d5531379290eab68c9092ab039c69148cb8cea0a8a45ec6332f851dc66698d2e855b0ab43b881a11a591dc6729819f1c7d1db6276862a8c0750bc0ca45e198b62cac584857d1689121e7e58e350342067c71d4411a0160652206d0791dc23cfa1e0ca43078206840cf8e32878339740d98f5c855b3da473481b31f9d0aae7ff8c9f12aa4b0a149c2ad05560a4c85842cf9ff6067c7e1429b835206b471b40a59eda06fc736400d814a1a642d685b70b761df41e1840720060c4c006815f0112533c228933308de554c14d810f030a4bfc09780e31b8a0a1c0858c0b059e0f041a884108783302ca9d823b052d0b3e34f8d808537554c34c83131aaa59dc06942979bb24a1a006c77d080e0f0c801800d02b20224237877b0b7616dc2d680a5094a04ec9e9802702320a5c06181970532277c1f64297801a12942dd8194801b1df480182cf25fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc00788011e221de40b08c4b0c8615cc2e485cb06d60d3c1fa8ee91e050586000803b19d61e64abe87d119fa570c68741258dc617242e7843503124ff41ff83612b12003c78887791f26244a08fc783002e047c0ce8c4b0736191431a94fb02c1047e00485b10f0e1e0c6948017086a00241ff800f0ef23c440c4863d0c8a18d414f8913190a311ca1792d7138634ec60c4097800217244bd89a5082e26ea00bd069012e057400b8199069a04bc8e48027023e48fc521411f812e005c0cc834d0f06542c322863505420fb404b801703320d348e4815d025e009c9f380d51485005e00485b10f0e1e0c04b950b0c8a0644382940111364db400b811f024a04ac56d47058c8a0644a858635053e0e6c32286e307924724a0e8cb7193a06dc6a9411f809e290a04bd06907360654a1786e10dc61e0c3c38009032e025c08f8371004e1b5c367885501f218f432282df0e0a135c83147058012065c3be80f901860f7c63b40978012000420985cf0b9a1f0404b879700660144521409781f2138c0398adb19023b5a004d069012e05740048453821e0e6c09740098012066400480970002104c14c81850f0e0e6c092d50b2392191431a839d024a290ca0d87c9053d0496322863511be0a7ca0d8a42812f025c092434f8002104c6af8bd9069d0496004819c812f34a466e84350f0e1e0c613800108260024a7b85cf0b9a0a6404b824b01ee0c4c1378913024a014c3e4836b177217840524125886a018ca7b872b000200ec4848c9700d621a422980550e0a040456b8cfd191632940928d0e95af1cac0008ad7251e3232229c06329ee114c8a98d7c9227018c000841318fe33cc64e87b10472244a04bc0970c8a18d414f835900da34046238101190a30aa66ec009032d321637183610c8a18d414f941c98571cac0008d4b251e31fa1c8c92112160f444b74009a0d230ac00487870f060d340c391c90722092c46f87c91485237e36b86e3071254345214391869a47240c3950b0002104c32285c90c6a0a8469b83ed0722191437183cb00c64f9c1b588df192e53dc000803b250d30ae0c88009801241a2614c5e11ab5308600084130c8618d42548c2088a7000401d8799246e1f644328ad71aee35bc2298c8a95af13fc9454009984e0004209877d233a1e0ca8885bf0b1632140ca80090002104ca888d5b187605a4321863509520f341cd8d2918960fb41378ad700a6308662285e095af0004209951119d630ac614804b2302472c6108ad698971b5c3718c4b07764b12642c0010826190c31a84a90f061cac0c48d63247a178263bc40118ed32060c486450dc60f7c1e5941b06da290a614c001082654446758c29185531de3db8c80984f548ca9540098e56000404a8c8519c233740048c269853012c000803b0f321e6c94087df042228ec0058cfb2ace30a2615c72b000230ac6878d0d001231da6adc72b000235f46bc8c8d001230fa65cca0f23122b0a640c72b0002356c64095051971454e000803b29ea1174031923710ca4a2c8a996f8992f012c0248c96a2a7140ca83428f851e526a452ca5d149e29444528a54937f17a44df514f8e92465a7e3c6611fd93c86790864c9e973d2c0da81a91f8d3d2e7af81a31e9545369aa89bca0f741ec1c1443b88aa10ec9a384d29f1f0aac243848d05593dae36994d3068d1b7e7c786df1ed640aa89ec729070944ce0ef91ed041944be66687aaa257052c0a78eeca1431184938912aa0bb52c40f24f0b8fba1fd215dc68905753be678590a106764172648cef9029a324277cd02d02923be268cc0dd01d63a8a65dcd1919753cfe25e92989dd7350c5ad4b7d8a7201545be4edd8d961b4429d4ed3961a2bec5968b21241e2caa733d13d1e7e140c8934d638002323466295051af92e1e5c38d6290ab215439d4c0b9cce302a760c03700723baa733c4b7097a3b0268dce671db932ee68d8cbb028a3b4a842c72f2df140ce231846508be449277bc1030f7d32ce34f84d4933f267c6598ef69f1f053c7c74ef79dee40aa744c4bd096e3a2277bc149029a3bda791c233047a4212778d5d304860792676cced1de2052c8194e7d8096011c73e4ced829e051c791433799da3bf419b8f12a2434d7c890512d88c24712895c4610a9944a639c91d6a243097c3398f4f1ea61932881d1030a323e7a855d0ab2e95267638b899ca223094c3a196a2a21310dc59250ff87e63bfcbec50fd84a2457a6d7c33b1b5d2f8e5f18b409faf1bfc9914f9b8a2a146c7cd4be589da3f5a5d2c2ed14992e7e5d285930b1e2e7a5d2cba50b322f9287cd0f30b2643de2c78b0ea1e75edc5884ad587120e0ca808ad4a1cf170c3428850a1b319848e644af89b6199c25750c98cbe282a863c5692306486a85ec6932dc142e65298a56a16b0bb45274a5394a62962855c79311a62e3213fc65705da094413f4edf8b863b7a111c2630445303e18e835e981b303460747f1971a1fc49f64f978e1a5d1a28bd0f921ee145c7cb50a78de61bd45414fb58a2e14547da50a3841e17ca840c793118a4f7283fc6f513fd41eeb17838891db121424188ed006541ae2329272876b0c5c1da50098e321bfc39d493987e624e4457432b84d20cac0f24dcb9b96123c83542b5856a0adc8444e77a042497a63ccc791ced32ee68c8d1b1ded2e5e11e8cba9723) (ReplayFast.packedGroup 6 0x165451a45cf8b2642aa2e6c927250d172e37586f317c11726230854f251a4cea2d5d14d07951586015803109062b6229ecb0d149a264c5964515822a4caca50813a89a306b47c544cf8cca1ac2256c66904b60bfc7bd84ea88b71a1c3408a6688af4cb44fc44539a3e592a161d1cf00020b0a21dc43b2cae06bc0d58e4088773f0482a4435a8962b2a201c63f090a2f2c2f843ff80021f5a1e1c3792f5e10021cad0b5142106960d28395037a06c40e28e46872b06943148fd5037239ba0d2c395034a37cc7e441a5834a06bc72643958c5240fa16cc2d908010d3e1fa8ac2869b118c65942e58b16346a170c58f17c90a6634490fe851705a482d4275972248a204ac6d9012908de3bd973284471b644b141918d26088a0b0c6eb1561053e01a8394826b15f47054125a73218942b0411f8b1a216a066c0df099d025627d8c0080c7163435c40178cc2243a007c4571955002611b896a8003003c2dd8001002e018a000c00f0b76000409a8c45001e18d43678009012a047c0c6875f0bc1025609a800f012a114a004c00f03a604d400486e30b92172c2e792350316063c1ff811f264a4ff44e0923918f62aac55485fb155d025e24a8afa812b16f461d4001819a04d400780011afa11741a78699264a049461f809702fe33140478095091e0394ab3928309a90496007818f024a353a09ac00f0002104c2de8298819b16ec00740979afa003c0008c8d0a06114c24780958b7a35e2007c0090dae1b840078095002e16ac4cc83c2802f00042e48097002e136c09a80cd0b06105c3c289e2819b008400f80090b922fbc4d885fb1355005e04b800900aa014c00086d70c7a09d400b878109fe50242fb409791ba015402980510b9634446b88a2d137d0256007800108261b5c32186e1053203343bf8063012a16b42b98999012e123441d8d7a812f00242e485cb131226142fd898280c70004209829900aa3c44028806300a600ec46e8097145a04d461d848d121235dc6b682e1194504d602a800911ba025c02985cb13122614229854528110336007800108260a64145400f8002104c31a86cf026a1d7c3c2814f0b6216dc0078017023e03341a68160819b005c08f800109fe12540c88c3c801f1b5c370863505ca0334007853b093e47220a7c1350d9e1e1431a875f029e100c00b800108260a640b0848d1876141c0c88c88880716b400084130532002436787850c6a1d7c6bc8d8502c2123c61f8d6b18ce12f44be80090b92172c5d58baf0c022eb20a7c1350d9e1e1431a875f029e00042098299002e058427f8434829f000420982991af20b940b0848f032230fa09ac1350b6e053a0b0c0090f5d053e09a85ad029e190c37085730002104c14c85e0829f04d404ac5cb0b9a338c04a85ad09a236140008d7908b635c420184b7029e1a643bf84d3233a211c40f859d0871053e6bc84b70002104c14c80090b92172c0a784a116e6105c5d786011755053e0008403001217245ad843b0bf62eb209ac6430dc20d3c09a814f0b62136c0b04453801217242e58b70886b12346bb414f984204d61a7877f233a190c37081350b6215cc6c28ba921f104d66718001069e104c31e86350b96173414c85bf029e512404080850d6210d409a92e7194d04d60cf8cc5026a069c633443599c612b497f8c67034e329c08a957e829f16fc6718d7d029e000404a834f0efe00ec209863d0c6a35c421a845302a61ac4239830124d64d7467f980b1a21114e62286d70dc214f42d44435800235c42018d7908260a646be845d069e18f431a8c8d0a061ac422984ad180e10d46338b8b187d12b66718cc51d16068463344539afa0004281845d194e28b425643ff801217242e58c0d002e25f42c1857f16fd03366c280090b9235f436b86e10a6e35c428a80cc869f00242e485cb0c390b960008d7d191a140c00b428b8012172413a878112fa278213ac0090b92172c4ee95a513c9005e00485c90b962dcc00485c90b962f4a004c0090b76005c46e805500a2002400084130b7a16d414c8779012d005e00b85bd0011005e00485bb002e41a2092c0010dc617242e793fd0316270467f88e91919005e0928c47188a005c12580090002104c14c863512b653dc3c3877d0b6a60848ce82751eea542c614427584960024c108c45024a311c2e485cb0316060405a8adb0516289c1b6834f07ea2b2c56485f91599005e31a80090002104c14c895b0c8a16d417282a3002e178413a42e58c6a256c00486450dc6062c0c08d2906c20a7ca0e941b1aa632dc0dd8c5685c313fc1704125824a16ec0044125801216f4004818d0012063c0008413053253dc00486430dc21e0c2da81611ab5047e08f80008013002422982e50aa616dc3be85ad07fe190c3708573233a000420982992d320492229c739001109d63228635053e000420985c91a9e349467f90f504e90ffeaa992b2869b064445642e58012000420986430dc217242db87830f0e16b414c85730bc22fcc78141618ae61782092c6e306be00042e494fd21f2323a08fc4ff0a0e322a00bc001082618d42e7824927350026834800902ba114c00b4009802e002431e86450f0e047c07f824b062204941b68371180e0b92092c72b184e1e1c004811f280209bc00b86e100021e0c2d8877d233a092c07f83111ed204940ce919300c6)) (q (ReplayFast.packedGroup 6 0x264a14ec25d09d61a3ca17829c95472a8c0cb46a19d62210462c84912f810a7633482ff2f5e077414f417182e22f845408a91283a2f6454381712e1e144432f859f14f20fd43c38a8f1fda160c541417197b22a1c53c8a91121650741e68a8d0ca62fccbf6867b214e2a0c54083f50b3e486c46888cd110622443c8975114fe57ec06093670826132435082e702e20a7497a8a8897e72a343be8a8f2fe22f645438a8d0efa242c60f941d151e181c1938225189e2a22234c8f3088e1444a80846909964394397913e97b32a045f98a930efe2f645484bf39522165453c83f50d0e604c5414a6194c216048404bef88fe5bcc9a64bb5a08e3af40d38fb090770dec41d9552975b05340738c5c955f412458549479ae637ec4a34983a02a3a1c0d08fda84cf260c13380d0955701f497f490383ce1bfcab94117822e1494aae423184621efa45ec3510f55057e0af9553021a47248dc852511dd1f1e14e8f4f1ea633323d6c0d9006a4aacabb4643a7d655da2f9c2011281153619791c887fb240c72243559fea3e421a9d0e51bd63a7c1c390de85973f2c7dc40b3917a00a412f83df28de279433a82cb0c86488491f94c1113607740fd80311786030424483532c9a4724097815d2a8258c425584db010a02cc223938d2b5102ce09e8ddd04de4fa41fe85b10a720b8c1aa854d01664a043e381d119de3f122a6c0e101b239ba1aacd9f1b9237fc7078e111bae381406d84ff04660d521a9c3df04be226c45e82cb298251bc0149221247e07740eb8247178603040ea81d302fe351c5fc84ab08ce17cc1a983fd0efe0c421a9c1d503a60f7c12f889b2442091c06084ab08ce39fc2388451091227941378c070d321e1ca8085b506a62eac17185130a9a00d46db80b30f5a212c26a8f171e7a266e0a88cbe8a9b39fc6d58dad1b0e36946d38d2f01be08c40a8872f133642121a9ce7f175a144c557835301b2037c6dd8e091bda37947008dd50a0217a419c8aaa86a715345da84d5108e2fbc6f383531c052fbe4318037029615243ce823f1bd12ed601b8e071c0237540a595448a9b0234aba93df0f4e218c2a690e106a644c22a6c14b0a92153439790e2955f39fc5f78aaf176a51440728ebf1d2e052c39790a0976b365c6c78d9b1b2617a425b872f17692abe7628ea31d323b1c19c872f0a022aba5f7cecd1d3e367c764814b047e3e825d6ce7f05c604ec5d68bf3027e040c1198c011a462fbc6cf4c0783aa0f7c12f889b2442091cac483109803472c70791cb0f3e14047084bf3a13e425c84d909d1d0a14040664bef81ca3b22165c63f07be22f4a60934924420b2c1ef825f1136091c07f86a706212796196816f111922f606083df04be50941ef8beb23ce097c44d9221048e030402081d3117a066421189e497cb094417682b897c31dfc5494bd9951a2a0c379857f2f2e22ec90e96cf15011d662c1875897a70aac1dd963a9797372c8364bbd8796060ca4a46f18cbe1bc43ab4baf82524b242819582851f03dc1474bad9c8a36f47db83871f792eae79d8db11e820e1c71445498a0215223b6c5910ed92ea62d28446973f403473d81a71eed177608894650bb92e4639e90d88fcb198457a87e504f92e2e02892ce96ff131441f9780953b476454e493982da13a42cb93c88b332bf42cc8785127116662cc8af892732c143c18afd160e1c543038b01129e5364bfc8abf079a29fc30089391606512c5244b7d933a2c0a5b9d3e12f32233a4c1d355130528a61908a2896e31a9431e4af58cc21d42576cb9f2c3d28ae2ce859f14552b6e5648ad98c0e2b3a4e8c85913a11c960f3872484c309847c44ad7958e0f4c5094ab98cc243222a3c54715a528b65168b2c95630f5450f4aad97be2bd401e8ab895531b4c1c049878e3a042c46e9478912f4d2c4b84063886e018a277c98709dd0b8e17190f305c6225c87b4a6787a22a1a521d11d221a140c7984a2d961629745768b1c945307e41ad4a27879e39421f9c3f314a1280e3758b2894030f6c50349f987ee29424f2c16f1bf9278e1fa85970ac605b423c86bf0e0127860198b7d021a289a4eec59713ba226201ec16d0de60c5c1e88757007a22ec317975893bf0fdc52449dd8f26234c5ce49cb8cf6604a4dfca01155926ee56084cb159926aeac48a568a2f145c7cd91028c5313cc26f8729294214ec22481370c5126661fb8c72931308ec8df8392930f16742cf8b0e89df13bc59d40018002453a4c2c0012265260e0008f2092fb00048b942078002081a4bdc0012abd25ae0008dd892c700047a8492780024002489c0011f19243e00089ca921300047c148f180023d72477c001202523a600094ba91bf000470a43bd80020ef246ec0012ac122b60008f9890b700047a3483b800223c21a4c0010691099e0008266903f0004656409980020262400c00111dd1f5e00092148f9300044c347c180022ef2307c0010c1d1ebe00092248f2f0004bbd4781800246523bcc0012e6914c600085308ebf0004af447058002567a373c00114050476000811c8a57000429546e38002554204dc00101351b8600095808a6b000429a41178002045a36bc00113bd1b3e00093ce8d7300049fd464d80024a6a088c0010221191600091c28c8700048d0463d8002193231ac0010dcd18a646b8bec8c4b198432f8a288bef) (ReplayFast.packedGroup 6 0x1c42c5924100a62332038c06f00e2252c2d0894280e3259c21b858b2482233c42c8849127d01be2da87830f0e257c4b7858b248223343c888d1107e014c4a585a1126e250c21b82af0c6224bc0bb93671242239ca02893e80a7454449f4045808a1df44ba4045804a01144b3860112bd01163bf8974804b255c02a80532d39008638c85f48027004cafc8957009e015449b8053008a009403780211d86425c89a823300e2560c0a281a7036623d47f981810a221eb47024071809e015449b806f00423b0c2dd8907209501be49b859b009e015400989370efe1df4012806f171616ec0d582e480df270c30089c4804b0154029804f00a2359c01284bf096e38fa012c055009e01447d984bd1c79004e009802500e224dc23d805500a6013c028806f12862e2cadc85430b7614442bf89b711b626c42c986eb0e1a2e341fe88f5119e23346908141033e21e490687310ad213c4ae389ad0c0a0084118909680df009449b8055009e01442c683fd00de25d2038c93700aa013c02889f50b260ff44d984e900e2013c02a80510b260ff423d8b8b2b7216ec4f888f5171a067c4364071938e01be2c9847b00aa013c02891fb09da2334906856913b206cc2dd9592804b004c01289d313ea24dc4d9805500a6167c18889c723f6233c42c80710a862674b4e89e8804b0154028806f004a128c4d34025926e01bc012412987ea606a012c055004a013c03989b7134e26948fd8511119a45bc3c88391084e25e40948477091a524435089ad236a23fa1c8d367296e23ac0b4817711b2248a037c937129625d402a804f0a22160c188859f125e4d3437286d900e201bc029805100e6156c39c83848623015402884a280e301540278511004a01cc2df958309fe140409492c90856109c0c5866d2e110086029804f0bd23a1425c909a8027013c02a806f00da014c028807100e61e0c3c2877b004216ec2ad851317764d84189877112ea24dc2cf88f507fa0504188895f11ce074417689070f8a3a140098ec2862301540278023872242ea010c05500a216fc29c8021111e268c2cd89c88043015402885391286008418889368043013c02a8021003e008c012899516b6560c2a289ae862301b402a8053008a013c02880710a22560c1fe81450a323b0c84b913509961de4a6c869f046642ec3d6831306223814aea80c109411de602a9135009e3b0c0a2818f031a2eac70281030a02190a318c055009e0144636462f89e61d2438d89708a23302c5d144c983325eac0ce44c39cca06bc0d58e3a88d3167c2ca8c0887233a4425c90be85df4d6c1bc85f48573132c2448a2d168d0a7607c80c282b71dfc3be800116c22d745488b2b0b461c8c0ad8b0911e61804b8d8b5682b72c6cb3b8a5b0cfe2b4412b87230e8625a432a84cb08ee5fcc348946107de22bc0658811101e23243f6883f0572224c43c8631057a130c17785c7071a5512000c001053a2d741c8815b183e50743be8b6104ba181c5a797f303f657fa14ec77f02b700041c8941d079a056c9d283ef0802096c2348b5d0d1e13ac17f942f16360a7416f8bf1041e089c2d08b5711123e4a234c001274a19ec0ad840107de11a41c8941d1636167c58485111f2628f4468883f09911446548874909e616845f88a7d2d6207ec5a7860716c23144a0c855322b247241b68b2b1e2a105c19c8f3888d300041c8941d079a5c3c3178bf302b505c63448a3c800300049c0817107a211a43bf8acc88d300049c08391283a0f3434c84690c5e1442234c17107a211a4560462f8c5e097460f446980024e040b883d1072250741e68c1f0b4600c43bc8f93001a166c3be8acf08d218045128aca8ef3477431c877d159e1de43e388a08ef30974913860705ce5a24564462f8ef218ba262c67d08ee132c262462f81824d9c26e921f274652f2000c17107a218bc28880010f8e2332000c17107a22b04317851100022b342cf8b7f055e10c49198b8d1f2631445674b7f82e20f443178511107a1f1e3c8975115851a862cf868701962dfa000cac10ec20e443508a450802000460046a1879a50743508ac1072213ac17f868f053a50bcbd78bf1041e1684a258f9311122b2a350c3ef0f661f1c930462f82e20f44a0e862f2e1e2b32317d41d02e20f449b3847f15821a1c3b08391079a194c8ee8bf31f26609446888910a7e29142d88c008a7f4d9c29f972682b7507456886a104b60f344b78b651dc2056c7c984f323ba1684bb6863f2ed62fc20adc7c724c22d7458d859f0d0e144cbd988d1119a20fc8b7815b161213261578431236a32520adcb1b0f8e2a4423f80c126ce5f2c0ad84c9192a05a4260862f25f91a860b88ad124ca50741e693a5062e25bc52d8b1b0b3e30042d08f932f661c544688b6702d21a84a178be08d4325bc52d8c010b42167c3508aa30b664d9a600cbf10052264a5f9c4010e9211fc33a896b2e4d056e551815b03351f1e3a4942f0f8e0bf491f930125b617fc0cc815b82b6044a000d41d079a000412d82ff09d650bc92f4001879a0004a17930f17c34fdc0cc40018f6e05c49d2941d2e1e16842c580011f265ecc38a86a111a10006343941d2e1e19a42d0858b079a0f442888a451f2611dc06597b318b223444dc883f049e131c2da843715462b2c34680008d432b445848a5b08ee032c350499381aa))) (q (q (ReplayFast.packedGroup 6 0x1e4c11c84651072213c462849727c629ac072814b0f321f440ed869b046e205455e41db83b618840f64565ad62088492d82de89c75ac420044c18d721ca427296d1094111162228785164d1116222894f164512961bf932b070112665d28a0e888b1e0cc164425aefe0fd477f43eb8a761b9489e43e1acfe0aaa1c1c881158509663e282592e12109405e806e843715fca3941f3843607ca177c3f5159d0ae655d8ad3163a2d645498b2d16c62cec2778743062e151427385c30e2e215a152c6cb2b0d090e12e8f64826b19cc24f8134839b0dac4a041358ef6577c09a869907d619cc4ad861d2bbe073400981350d32279412f8383054a02ec05a83eb0ce6256cace8a770d961b4c1f0824324020d8c98e88af030a060415c8499070a111417795c7236614cc2df4499a0360d8c2f286992a0209241d1836d23ae538c271813d1bba00c40eb85f520661dc422385130932130425286130c163c8c2808bd489833bb476a81a71c35129601b8ef7246e3e144328548893340cc34f8ed9047a48dc3cd88650fbe0854782854921310ae6aef81cd002604d434c89e504be0e0c15280bb016a0fac339895b2b3a29dc36586d307c2090c900901b115e06140c0816907de0ae425295010492475c27185bf0b162e74466920d09322c84733869f21811296aef81cd002604d434c89e504be0e0c15280bb016a0fac339895b2b3a29dc36586d307c2090c9008363115e06043688385088a1294177d4d105dd129634c84a50b7e46cc29b44a58a66571a222c13b0b5212943ea4243a7d23bc48f082432472530c1c2844502750a961c181cd04be279409a869907d619cc3a29121054a513c9f48247025e01bc07d819c89334eb42b2847915f50f9e32a865116010e0eb9081cc85730734b908013115e04d458582b9163907361c1877b039a0fac339895b16c50e0e3bd81cd026a577cbf442c5acf20662104c129162107361f5867312b6073456781cd151e0c5c10481350cf60fd45a18b290b2e24e47804209839a04d49b086cb0da21ba437e870317de2d345678a8f0412477431f86991632167c09488d1160e0c3430e4209862e170459b8b290e7e1c5427388ab119e0fd48f841cd858a082416281cd26c21c0c3688bef16024d8438182c5026a2c4c386867b04de1954265838308ee162cbc4801f11a2233c41c883f10f2126426284c1008e037422c86130e1a2a241c686a105e50e0e09a81cd26c21c0c1628b1309961954368870d0e561de42b9825d08ea18fcc1d859f0d42007c4208a5305ce0314b0c42c58c0e04d20e6c1350c0e0734104d5df1645073609a81cd0c0e577c59e41cd839a187c38681350cf65d343038abf29b62b220e6c1352bbe165cbc48607119a4834b5a8b12826b1e1411b8135115e2c9c9e881cd0b3e2c5a0e6c78507d61e0c5ad823727c2234c3e188cf10b20f9c3bd8135115e29dc3688bef0dd21b4c36595df0ce608241c582c5026247249c98b350b424774a4e8779104e192c31f8169039a071c06281cf033a02ec1c1911f221a141c79843839de20f0a162c38507060d8c200825b058a0a7a104d3e1119e21e438687312c66150c59a85a12f3a209c8e48f1506da290a09ac2370f0a04d42cb8b40826b1e141f5878316b608dc3868a770dd2577c1f38673164e2d0454684e9026a2c14060801304122b3452b83170c5504d62748b4b16b61c34390857d026a26ac2b18ae288831b4436584410a6d082612d93b3054a091c104802d1b520664490819a927f1b2c3698ad491bb0c74085955311ba0dcc1ae4937870a0e0c1108400925f0e5c0ff894092471ca447745998b322c2a490c1d3025d13d627a8aa684030804ae048b7916e004a485c33512ed02ce08897068027004c059426180260982483c01313c118a600986288ac3004c2b04275802609d2144c0130511136600984d891bf004c46f430180260c0247fc0131dc50bee00982fa91fb004cb0848f58026351a475c01318c10106009804091cf004c60f48db802628c21d4c01307511f0600987c091b3004c62148b780263102457c013116d229e0098c389143004cbd0489f802630da447c013186922260098c3290db004c6174811802630b2406c01318491f1e0098c22812b004c04a47c580262fe23d6c01313011de60098bf08c63004c5f6460580262faa2c6c01317a1155e0098bc88a7f004c5e144f180262ee225cc0131541128e0098b888943004c5c0439180262dea188c01316e90b960098b6e8463004c2ab40898026229a039c013169101c600991aa8067004c019406f80260222036c34b2f59015653a94ac80a306fc7ab404f8356398a00fc67b113d004e00985b100a2007c02780710021011614e8194803f24fc172805512de08c40b480450ec2004c00f85830afe24bc4a584db08fe05dc8ee895f126e223c490867b0ca60fd4c0d91a3101a234447383cd112214fc5f9899311f9015600985b102d20114009805500a216dc29c87830f0a250c4af806d121601bc4a582e108f624da037c0450e2a05a402a817700de24842ce831716ce0c42036c01300da01ccb4b84e2862346d447e423184620b962d880128463013c0288be900e316f4009406f9a12257a029cca111a1009612890e68027004c029895f0f0a25ba009c013004a01140378d0680a724dc0098025008a) (ReplayFast.packedGroup 6 0x20ac41480611936012402f85c308d62d54115806b01d6345c6e682471a0a28bc67840ed90561ef40308c9b01da4cec63e40ed904200ec047c061193601242e385c5031605fc6188cb5011e04243c54093aa7a3532045c05f00d315246a64067aa663502030c0931a0a08cc0348c7d006e019c69e808b0126341402580611a92017c2e385c3042a1e8c3ef80ed049203f468b81051a8a1184a34879b1862037ca178c54820b11b407f803e81fb022c07682490b8e170c0498d05042a1e8c0348c7d006e019c69e836d1a72012c0308d4900be57346a2846d01fa00fc66880f3035a3152076c0611a9211942e385c30126341410a87db0fa2170467881ef01160da403483610fc221ec3ef8c7d006e012c02f879b0c2e185439582f12dfa345a034c08b012634142e385c30b8204348e49465065e33c4116943480cf022c0498d0500ce31f408680ed045a5194678406780c2352422e808b06da34e40498d0500be171c2e1850300d220a441587df0f7a085410c822f05520adc68b8c5501e24c7403340ed8b8e170c0498d05042a1f6c3ec80611a9217142e080ad88ba107427f8d4c8137170c2e0872f047e119430b409386e2022e69380611a92017c2e185c10e5e08fc232861710f620241c940698b8a1704281841c80c301840348d0506e208fc693406984660186045806900c23592045c0690b8e170c0568d05042a1f8441a80610b8a144c29385291aa2350421c843f1a8a12fc62a942f2b76064a034c5c70b8602b468282150fc220d42e2808b0a26149c2948d511a8210e4034408b8b8e170c0568d05042a1f6c3da804b00c231f401b8159183a17142258cb5020a1e340458093011e315461880ef019e55746a6809b005e0ca42838d3d08de5a2c2ad80ed05a61e92056c0ad0b763342056c3791a7202b429381b11aa102b60ac81a327b632d204dc05f2875019ea1d8cb480c330740af405f8b8e170c033805f19a2051c0a6814118fa349c64d837123923414a19806080d316e46a240618b8e170404d405f80c2019c2e385c300be35240a5814502a231f464d8d2702fe04341b88373196a341410a87db250201a204dc32f06a207c2034cc1d03163534618808f015a4c9c24484931a7a3514832809a80bf017c02c80670b8e17142e18069193604fc63e84bb1a0a08543ed817f092d12ee0348c9b0286349c09f8c7d06d634e40bf81b51969125e65a81090f1a023c240c18b186110f60bf8cb483e307c4678406980be016403385c70b8a170c2408c5500d2040408a810d196a31f404981490f1a349c3ed8371042a3412034c06900ce04f460e85c70b8a170ca5484b32372144c2928d4111de10f441987df042a125a240c06900ce04f460e85c50b8603bca4494a9096646e428985251a8223bc21e88330fbe120424bcd0506e2349c8e4814918f912062e385c30429036606c8035028e56c44024415a1e23e540e08ea0868333e47794331858e56ca17dcfeb05f30be40dd81b71c710be672681c11e990a067e881a3035a392a13dc0a10af5095633d867d163902fe17d825b0cea232c14f80bf03fe01ba11bc2f90fee1b720f6c57d153a5d2a0f5c71b23c507a62a985be83b7180421a41d781d2118c67392f08247140499d409187ea289a01ec3f108f616540b686cd0d861ad435e86c510e9005e1fa8016802b005401e809100262b4a00ac1e90f062a4c50f81db165a13a43a0830b2a5a5f7c3c181eb0ba21bdc8308363041652c41069087006200b40eb8f1b214a021c041842b025e42dc787803b082a048c19c833116ca07ac2e0938b0ff6230c3d087e30bce4b4c1288255002907a60f48b5e83b7076cb90803d15a5076e01e8ad30122004c58e8a93165a2d9432c8ab1152d00f65498b5f007a076c3c181e98c0e2d8a0edc3a50ba22cb437b9291143e2d94328857f0eae076c46185f913da1f8ca25893b120100f609a83a5165a07a43288a9316ca15fc01e41e9965a306c32c857f1559076e328875711821ff446187e3062e07ac12983410c0e0a041a186090c1631c2072c7d7105e09949f3868f07f212040b7976b0065024659681ed03b613a458584790afa04d4048825f07be07a4072856702d20c9444640e5882e21c407288392c8a25cc3348c1a83d307b40488135161615f427481db064a22340b4856701ca2f02048c09115a5039620b86f90ba221c443787931106213c46293a90a1e0cf4378409183da076c37c855d04f6174c11b88bb01222ddc09a8b9517060f443ab4091846e22ec426883704f617540ed81e90ba600e418b81ed04de1be42e8847909762cb4274857d27c629ac2fa8509092e039419e84650c3e1e64940951901560244925461f826a27ca13dc23703da076c43f827b27522cb225dc58107a21bc213dcb7704f604d45ca427b862e0f443fd423796164874b928b2c83db2c2c59681db0ba2287c3e78b650f061e1489d41db95362a9455981db10e23cb20edcab30cb615f420b8479110620e49d4849727c608e4072846303da0244310943d03b507b655984170cb620e49f184790afa125c0728883275207b42e886f7122e24642e088510d3612ec2699299046e211455e92810bea2134427921d1182589c3ab827b2a3117d6274857d082e29ac0a5850883db196c559857d082e11e448b89191132494c442887110de)) (q (ReplayFast.packedGroup 6 0x16941df8e1f27b6554c042808300fa04f448682b1011606b474e8d931c3a3a6c74c84930a02049a045ce9521aa43448698f1308c214046f08493070e022c86790cd080b10145d442b1864a554c0c493d507925d845bc84bb10350a06080803f07f63f441408fdf03423a52080c03f07f60ac425b85a5113a4c3c08044b7a7a64c3c158d3e7275600fc97f807d27b63832080cf4b1fbe5924811403f81461df4a818325007e034c97f93e4807f028c3be877f090248ec1588773064a0fec8f484b710a600fc2d583712d2500fe3be877f2476168c2d285b10b5a1c8ca819501089a41ecb178157007e554c73f813b045604042378f2708ca13446a181450a8a1262268c771130644ac2688e4f1c2614043cf44d1835a068c724446f8efe5fdc5a08a57162e1a2c23744b787f60ac42d185a514e212dc3bf80a517ba2c9a25dd533266112de051877d07f60ac42d28a710efe120491d877323d2168c3bf877b122a2f8c24c80a50afe4ba2240c32507f64f52158d61307be028c3be93d32c260f340b483fb2a0648ac97f877d0efe48ecb3b877b0562120424bcc75092e07140d88e5c892f3a440d6901e89032f8c6a192e90dd625dc45d921d0c02231cb73849885631df43bf923b228e19dca3096770ef60ac45f192e908df1d0452b8b53162e286454685c308f60944330887322d90ac63bf9677122a31d41b88b4114ae2c5c2ca82b088d759dc98740a381460f6cb0940a388de11ac1fd80a3274d0efe6e381a709a1028e3b786e702161d1c08e85a30b4a16c42c583fb26a61dfc3bd877d04ca028c1df826926aa0c2c01987650812554c40d848088df11ac18f83fb02161d1c23794610e3e46442d285a3023a13f2240c91525d23bac53d8be325f20512237c3fb2e3e2414237876f0b4a088c373446fa74e1904a59446b87f64e2222fc1b70376390a1d4c3a90aed1176292892280c30acc030444b8f92237221fce6911a24902087c11b021d10f674f8e29067639e221cc8ed0af5106e242803287930f2c0c483c4856b2974c0d8a4a81cf16c42de86a90d5e1dfc15a87870b6e0cbc20d8a072aa61074a9d843b18321cbc5b1896512c22cdc681859d01ce0f2220ed2df01e61ebc069441b89c2137c1cb43c981ba39ba0e6c74b12460c7c1e491bb039a07940b98390856b1d2c15a88f1063e0f2408584db12461e5c27a42b582162222087c10f00ee09241ae42b1856a3a141588e9084d709ac0194399874204b45034397872e0e6403743fd8b1a2c8a1f5c0950d9d0f5e3bc802904c65dac110863f23ba088c2b9439584a65e3a1c9c8c714690dce46088cf26890d86426884f22aa23049a243518d5e33021a6c4bd096e3aaa1a4c5950b2e2c7217cc2f9038607140de8e2a867b07140e18e42866f112428842f19cae07047aa42d3945628da165c897085d0ade88f81c11d6109761fb8b5e84b33014833833d219508be7878f070566389a10ac22f2209003e10a851107fa4b24ac18493001e381211dc59715fd08d62f08be8845f3d1419c90ea845b2da457642198206152a10acf411f7a44fc007913482bb0574b46421395fa166c5b641f3864a23aa0f8c44f2eb907be2b684f1064e18d20eccea501be43ea0c9d0ed0a023c720b1d7e51f49057e8d6846508c60b2a0adc10b0dc60afa0a7c72907d5052e3a18894828f19b412c4145872a2cd20a0c77b02b504361a48e80821303ac1a6410584ba07ca07ec9e507ad03ee07b8ef081db012c0a740e1a65e0d3a057c33718c502b63658aa8813737e46ca81c11b69024e0e181c51c6d023e16391ce811b04740be408b81c2553a034c5ff2ac5019eaa98923239101860ec8039045e012c06e806124ea1fd4a2f87d30fba07bc2fe821280c308e406e82b324ea0bd202fcc170b062f6a024ccdf02a2119411f8823013500d601a8061193616f42d88cd10356354201acd4d00ce012401a8cd100c2326c0d48d391086345c0348c311a8a017c24986dd1a8a00d466880e90f9620c41a64069a85e019e0308c9b006a03b46684049806a33440308c9b033e32d201ac0351a92012465a85af00c2326c0db8d50809300d46a485af00c2326c6a881c12b1a315201ac061193601a466880350206042421e8c7c806b01a466880351a8a11840308c9b0092171c2e28067015a31f40498cb5015e3154045885f0f16023404740af9a8a01a466880670126563465a4093815a31f42308092815b018464d817f196a06dc2da8d50806b00dc01a848118f9023e0c08c3080d33514230808f18fa00dc02f80af10d2019c034408f9a8a018464d819f196a35340c280ad1861019e0478d3d00c2019c64d40ad80c2326c0d48d39033e32d40d38c551086345c0748461006a124c057884b0699019e289851900cd023e07d8d490b82171404780ac81f717142e0808f08be106c07d85b71a8903ee2468d4c811f117c04740ed834e3152047c08f19a220ac01d80af80c2326c024805f033e069c0d48cb518aa34e44218d1701ce08f4035408f904200ec07680af1a92140c0478c7c815f117c41287a71056208401d80611936012402f85c70b8a16e46a280fd01ae03ec07780f500d6345c62a8c31046608ec11a80af011a34146938cf104de1e2c45e810318f903f62dc8d4502c6117c410882d0076018464d80fd1a82510c2d78d5081fb) (q (ReplayFast.packedGroup 6 0x2b340068b5f07ea5dfc46488d530362c5a13fc785001a2d7c3c18b5b0e1a04d41f188af129e28644d58b41169625fc12885c10cba23444c68b16842f1c54273813c804711a45d38597178100760118e89003906d60068788829706d40df81a91fba3a3cac6901c828307ec62786d328d504f637d9320824f0fd40b683b480a70fdc0298170823f091c696411b84a2095c502408b8dca0c9c08d888e80c7460c51e403f841e217201ec00d1615006e394860e801b00fc3bd800d15a25fdc3be8b61007a2ce400d8b450c02085c5ab401b96561c8c00d859114b61a5458d860107625ad2006c03f0ef61df4031800d2cee162c2d1808b16521804a258b248117047c5a186012896022a08fc6f30ca615fc51a9797158222ec0b697048203047c58f400d80c600f401f877d001a2b1459b8a4f163e24941f886eb150a1b5c080858b027a2cbc587812702d22bbc50888d9271e2bf45238b30824f0ea43038b30820300f40068b1f00c6194c08085a3023f2c3c51a8b2e820300fc01e800d00c62b145278b1f124a2a141f881010afe160c5978afd296e23640b48aef1421040601e800d149e018c01f8ac50efa2cdc37583f10e46447cbcb8775117618044e68b33165e28e4473400d80c600fc3bd877d0296003408081271489040632981010dd6050413f8ac1023e2c4213fc6530282040433f8723019628d43008ac70116095c1f8869126821facb3a82bc82830a04561400d8296018c01e8723007e1df42d195fd04fe00345618b0d07e2032c473802901aa3acc3ba81411472113a0a0ca2522123b0a006c27f0b4600340a08b190196239c01480d52e623b3c28085831c522c1caa988f32b2905062d1800d0a8a450c2c188e7005200b406a973115822be449283f1296e2a040b4814115de283210bc5a30e46085a13fc5a30e4629643008a55042f1a442f882250ef1052e2cd8b0d0b22166c588859b1496166c031803d001a00fc3bf877d15822c6449283f10a8a2a0436b88e709f600a406a81410616283457782ed03763a320a0c0a3271e2be440b8b12819f19fc2664063807a1dfc59a80630b362c5a031c77f007e2b340318a57164e1df45ad803d166a4e0c08f8b4111ce00b401485a30a8a033c2c18b0511e62c5c06a8a25019648bc5a940cf807a1df48a185bb200655740678be8823f1c442bf859122a21db478689cd11620c6c42696332ece5a42031c77d0efe2d6c01e8b35164e151438887230d2a59dc2c585a3162e2d045ee847b00c64c645a941019686085c567403d8efa1dec3bf803f02021694b3b803d2fee295c59383f1023e2d045ee816d2e9e263c8ab8b05151a286436b84f70145047e8de94990f9205a458286c9151900f608085a52cee047c52d801b168a1f240a0401b87e2095c595816d163600f4b2e869d0035047e08f86f31405047e08085a52cee047c09389250cfe0fc412b8743029605b45a18a870dae13dc15885e115fe5e5c30388c3167a1f8c9c78a1315ae2f8c13f899709150ac658880a314262b5c57a830f27ad028e1f2892f21b6028a0a5c5a52cee049c329814b05032c8401e8b0c82971694b3b81270ca6052c5a18217807a2c620a5c3f115de249409e8a13150e4e3cbf3413d8afe5e5c45d8601118e2732093ca5914a22934375816d0afe115c525411f8ca61694b3b85a7237a47743e4800107de05a423a90a712164cdc45d86c5062e052c52041018b4a59dc5688acd159e291433f8ac30202047c56394990f92000455f858313761d5208fc6530c020e4c560410190321694b3b8a4505da28141738ad10ca617943488ac101960e4c56391bd23ba52643e4930f0c72192c55f80010b063a9c0c4938d147e0a82051c67501821f1412188fc81172d5c59f8b15164a194c4958a34807f0c941fd93d503e600fc1c5890d1c1a04c43bf877d0ef6022c2f29461044e162c2d885b50b4a0c2c44e95530ee228043d580a3042e29045468a81150e2a4432980cb072639740588e1a81474ba45f18eeb028a1cf438897e101462c5c50c8a5712b2257423d80cb023e45b433082510d1610cc4618893175a3122051ceeb0d2217943918653014628341c98498814745b446093410931022e3bf803f0716383405185a5064a0fec9ea8773024e2274185890d2aa628043d585b50b5a267c2d88101027a022c10bc38b1df224440d68e730676386a09ec77f064a0fec9ea803f0716243450087ab0efa2a3c258813c824f0c949f29145024d04f61c5830b1222305411f89651c49040601f838b1c1a028c2d2877305ce0404093c32527ca4b6455593da820300fc1c58e0d01461694aa98a010b6a16b419283fb27aa07cc3bf877d0ef622749748be31dd6051423784990afe15147ff40a3864a0fec9ea81f3007e0e2c486877f0ef659dc9e99613120a11ac185818307b6061c0c4849725d22f8c0518c1108de12642bf80df9bc63712051c30b25d22f8c10b89bf13f615fc5f3408b95161804546405185160bec0288e58807f00fc2da93d30306584a01fc481011659dc1fd808b24561df43bf8101007e5184051830b092e2f8c775846f0c022954b338b14811716c42d68101007e0fec14085a5011640b472f9029204640ac06f81bf08c23d7c9ed9553010a020c03e813d121a3bbc15885011b82124c3218387298a409c20290248117) (ReplayFast.packedGroup 6 0x5c840ed4103802a09fcbc488d1009209bc1f18a450c0e046c17681031591041e024801f07c62b1a024c3cd002a007c13f87830092232446a83f5233253545a140e385322962024c0cf079a005400f91992efe2a1a00ac785019e007c024800d168e00545a894d9026a0f344a78ad315260c5c50f825301c5040e32b83cd0fc61c9413e40e3801a4ebc40987932d6a2c72024c445009102661e7919880cf2c345928593087d0126561800d04fe04d406787830091007e067827f001a1e0c09a88af003e2b0c024cb2d16522a0c507834f2eed007e00f88af026a033c13f800d0f06019c0248b9314fe2c2c5838a0b157e4124bbb404980ce007c4578135019e09fc3c2800d0f06166433894b72f2623cc2778255079a0624b8485b72b76012404c88cf10b2038c0818a11158a109454241038a8a4e4c098937281c72a3c59b8acf05de18b2033c01f115e04d42ae80cf04fe1e1400687830b1616d42d885ad0b421664338847f09525c242099533285e012404c88cf109e216443c8067151e2cdc50d8acf05de288458c406780ce0fd43d991b51031019e0338a8514225ddc56240678dda1c343a684e70a8a29b442493932c661484286858908b204fc08186130f7600dc19c88770f3a18b40ec900b15b61d6cb11980880932d8c15c8b3b236a151418587b7080254b4857401f915e04d4067827f0f0a00343c1820700ce16d42d885ad0b42007c12a80e32606012204ccb9d2f120bba024c255305e0264893804922490266244841729fa3f3c5a884251591012628084ff20863cd4aa98fab19ae069cb468aab1d6d007e03385a10b5a16c42da8207091204d4067827f0f0a00343c1874d00920a0436586d90e161c9c0bd8135115e19e407195330caa12243a2866b29b258541e6807f010608ac90995350132007c2bc958b02d2061c0c492ff19760a1c4a38d3f1b3225ac10b8037020e057c14b879f1c9e1404826401f8c9618fc96d81c705be0b9c00f409988021a5c069894701320a769ed955303290a0624488af026a1d343a2817b0cd61c0ca6c9617079a102424186350af20c540b48187042e512c519830b0f6e100407190ad1e5644541c39116842f19e415c80e3075e2b145658b8f158105eea99855d2036590c166842f085a15e40408085010e1144a80802b27b65a34061831301a2267c5cb8da30ee20a1c14b879b0f3a384c7278d2b100e21dc1c785870a02401a024c0670b42122445780cf001a1e0c018804902f6109a024c0670b4216b42d885b5040e22bc2ae80cf04fe1e1400687830091071e5b1860116b1038e4dd84cb163a2a042128a0c80931c9c33c870b0d960c9c0168029006254cc24481350e9a1d14216842705720204042808708a254043b180c30626034409786e123d6267c46980e3050e06543d587c302d233d41bf83ef0092384c69f8297099624c2024ccf5006e401414b88771c9e34ac0e380490b0e551c8e38ef7042e2062033c489115e033c00687832bfa1de419380672d1610b4213870329b211b400d85bf030605ec36c857480cf1de40148207026a019c24485bd03aa030c5c240678f061e141408779064e122409a80cf00ce52742bb82b1061d019e98187790052081c2448135019e09fc3c18067170a06140c4965f06b2506c3b8950319322e5c66d8ccb19a60ce420c40678f0a1de40168029040e122409a80cf04fe1e0c2db829d00ce0ac4bf595bb041a589409793db26e65ac460c845317d20e1e280849880cf1de419387450e5213cc00d853b0eb6019c0ce4207891204d406787850f061d142c5877900520c9c18d872923ba46f4279801b0c961c0c3ad8827070e081c76e85bf00ce0a740ce42078ef20c9c0168489026a1d14264963106b201fc103828103c90e1e18d87290b1612243c28779064e006c381882723ba18fc32591bd115e04d4067827f001a1e0c2de81812b1a159418587b7080242e4470853d0c460bb47e7910686370034277430f8c960794981820c8563021c03f840726f10a063bc8a3f044a5c5c30e417b864e00b40429501027624da099c9e71649033e067800d0f065f745b140cf819e05ec1f4827f0266042c3c1874529b2572c3038ac916622c0449187c909ca2c8c158983082f7033c099810b04fe1e0c5678b3705de1f245948b43233227741e695cb160d04ce13f867b026a042c3c2878307ba3194acd8ca9125a05ecae5816907de18cc3278a5302662cdc50d8b07169a1f2412885c11652273c5a14133a9aa23443038b31142a1ca45f2861c819f09fc33d81350f061c542ce876311a21fb4067959b125a05ec1f78a530266181c50a93d7162504ce38a867b0b3a1d8c46887ed14364f5c58c40cf819e144c085800d07d2572c2cc40cf8e2a09fc33d859d0ec6234444888cf0f0a1e0c0998acf019e2b0a099c27f0f060a0438a827f0cf616743b188d11122233c09a87850f06033c50d82532ff22d342e089a91631033e273887910b2042c19786070a8a58cc42493930a4208fc92e843102661844067866b0f765b8a067c23f0caa253430e9547236a033c529428196525fe43038b2284ff1e1400687830e8a2d6c5af827f159a0a0424f97f92d2e18cc58283f5061e2cd42ce93e1119e18743939341164d0c3e49187c909ca2c9c5a082b18afa158a140c785151a1e1409a8a1904fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc3a48801016a02441f6873507120c9c194805f02221a54005405f802a1cdc39a87490e72024405980b5100216d40ca856f19760fb4137805f0f6e1dcc98788ad10b6029448a8955127a368c11e806108ca377491b878f0f721e8c03581a90246385a035ce2f11ca38c2030c1bf035a3d640308f5a80bf1cdc39a87490e7202cc05a88010b6a1cac0ca8cbb0b624c3c0528947068201ac06b903b00be3d8a06bc463034e36d47bc849301b101ae7578e3900bf14042e4400b802a02d439b874910021cd41c48329064e1b9418a858b0e72024405983ed04de0f34395944b2f7a23b408885790c6650645f785b50b6205a465d800b05ca4bfcb148451014a37746cc8947021a254c02f8ffd046608e473881a71ee1017e258923700d61e64432884b25020a0c06b805f01ea153c49e8df480bf00542fc8acb075e017c58540f5802a13542c18b5c81af0054258806b10f62d4430c861724820ebc4678af315ce5a1c575400b896216c42da825b055209bc04080d705fa113415083470ba203d41c9800a81eb08f40a580f50282124c557963515f505061198dd281eb42b466390188017342c65d806b0f321e3c43d92810f4603d430b8141239602ac005814b09260844841414ba162052c7c341419ba617a46ed40f59976342c17940b5802a1cdc39a8749012202cc1f6836d0dc602d405d80f5002a0dac048836d0e6e1cd41b2860f0e921b8c27c83ed0e7202cc05a8081088e342c05d80d709f60984395815d09e2060c2b8814103ca32ec626828d10b636843ba82d917d210ec6b48c1908ca140411e927282bb0054048836d0e6e1cd43a483ed016602d405d81d5032902d639b87490dc613e439a83650c1e0dac39c82e502ba060c2de80b5001a16d4a5b8141080205d6a2581f082bb13e427d826102ba15b405a8dbf0329057639c8cbb09f213ec13087370e6a183c3a480b503ca0a3414a81950ae2216c3ba840105b22fa421d8d69006e14040c8409b9316086404d41118e92096c47688ad05b903e6193877881ef03dc07c910b0a023ca207cc50309fe3cba07bc4a7223503d627c874903de030a05ac4f909f613c43bc8033016a030e2da819480e701cc42982750796120c242832d0065024600687370e6a1d240598787012214fc39c80f7293a066c0cb80f50b6a16f440f8d570ac215d42bb94b70ef21b9431c864b0c7e121406181e504a60a7c12281db23c103de00a8787012214fc00087490e6e1ce40ae80f70102021c00d896301f20674088856d0b624bfc47486e306ce1d743db82db06260a1444d80a5128e24f455781750a020d3c58e84cb17bd05d667c887c822302043bc96b1263a39d207cc5b50ef25ac420087b7263a105207bc0f703aa0b9207bc15d033a1d2439c80f711d215b42df80f905c903de00a853f00021d24a1787370dca1ce41ff86e305ca0d9c07b82db0f6e1d72048c7490e6a1cdc124811102ea02440f0933d068e3dac44f87790cde0e7c21085b50bba5c4c03740918222003439a87490e6e14fc474860f09f215b451f916b0802512c2278090823b43ec88084931bdd024600a873904920034088874911d215b439a8737023a519429f80010c1e13e44b18a3f073e07748b584f10a2e2cec18785bd08e60e74a58814715fa13bc0488a84873b313c5f9901a861f1ce4124800d02221d24474856d0e6a1cdc08e94650a7e183c51f839f03ba45ac200944b0b7e06743e2846d1ff633dc1ce41dd80de23d4ad385be82231cd439b81dd061e1d240889464861f16d40cb41dd8e6a46f42ba8577296e1b9427d830f0c7218fc242946503ba17c48a4800d073a07ec2ed934b01024d421cec0150a7e00043a487350e72406c3d8839d12c60e221cec01507de0db428b8b3b179a2f144fe8bc68727118c2329016871f1d24487875f01850e2e35884cf0cce07c21c3c199285e06921acc13909e615ecb77843884f7227406a84f304f509ce393831d057e554c13991b6869b0db4aa982be861f103c27d841a861700545a242ed802a2d8216fc3272d8d0416193810481373ea471c81af1ec60bec2de85bb1f463e940c08fa71c723ea404d84932b6e22cc42242b98f8e294212cc259193d0ac611f8233173d0a96511810b0cda051ca9a85f285472f4c052429988f64e2c46188bb14be2e4214bc0151bbd0a0600a854716c909fe00a8b3884fb11dc350426b8442403a129c015036a1004a2596b104420e1416f839d05ca0c4c0fd81f0832330644aa872b0322113c143823d20d500963318024842f2dc41514207a4d22cea0edc64b0c7e1214241976b113e23b427d863483b34b1c1a68ead097e443a0e3c85304d60f2a0bdc325098104fe39f915526f61e8209ac3f3158d046e00c8032819f0a940b2893e813336bc6e74091961e2b140488a10811734ccb3490dc80931afc90e8568803752742d0808b0035007e21a8a44802b1e143c1827f019e005402494d9026a007c04c97d30c0e2b24544983b2eed026609a972121725f4c386897f11a21fb41fb93d70c0e2c4a00fc7850092536413f80cf003e04d462d8783002a2d0c50d8b4d0b820264567972114b23bac1fb82510f2a2c6204ccb4301322a3a024c3e3002a01241e6801f026a284c083d1991409040e2c98a0c809301243c1810307c62b3a081c27f002a041c2cb80490206) (ReplayFast.packedGroup 6 0x381486f906f0f760024137832f1a590166168800700ea089c02680d12ac6020403e844d27b63fcc0d1904a800f01d411382d5009a444c003844d089e0204b0d400780ea089c02682d5222647046b082d105ae03bc02b8543011e50bc289852f1246001c01580a10d7644bc1f64007a21a015c0038059054e4464ad1911e81df01d41b882d081570344ab180f30b7d015e03a82d101de0ddc1b8837d02aa472402b85291e92512c44e405785a201346ba8f3b21be015c08b863480af0134a178e0505a2056403a8007000a000c02b805d00b61eec19d907704821eac1b18bf504de17442ec91350156448c247945a82ab0b4407791c900ea0b441b890e9285e383c04790c306f203bc002800300b63d0c3dd833b20fa1eac13787f305524c3c9fb82f281df042c03a82d1009a0de41bb837106fa0554077889d044e531c7a48d8311dd05560858d752272191422e955c81df14a46c1853480eb03bc9fb804b01de4c3c7ec804b202203bca848dd702d20b44062827b0346012c689805911f6042449a807512921a2c23d82fa81df012c1688279069603bcac681551fb20d9c1ac93e707e50d2e025901104f24254026909705a2068c7ec81152b7612cc2df427987f2012c1649089285e375c154804d212e3454168800307f60d2c7ec92ff06da020403e908d24ae4f6c837892304de09e404890908697012c154805b2a5e09bc13c827721224164048832f06960d5c846975b1e110fee02582d1303a0fcc7ec40099fe6437c79d800920ed0fce48f816d12910fc63db83ed80ae016485990d7223a37e48398b9904ee1cbc4c443eb8096013456585eb12510f8ea84819885673ad43a7422fa11e08bc19c8e9d21160acc852428587c60a12109c59d04250fa6444949483bb077405a43e3923a12542468db885eb3c2c17a43dd8e4e17ba1e7c64b2f350ece2c98b8c82f305e43d7421987a60eca00ac2190f9200521e3c3ef27dd0f068e08c530a290efe016803108050ef631f87290a8214ec2a892dd17ae17c21dcca1715160f5405b42b7856e3e9a1dbc769302647cc57d43b589e245da1d8c25f0e96248c0e681f907210ebe18392788753137405e88fc8243104c090439f8b1a19d4060801905890e76ba8876b16410e2e3a48a23089508ce1198a86871314cca22957e86cf607c06842058052028442d820486cb16f41a741bd86ca395c0de8eb086cb07140dd8fe885e33d9c22f82f0869f0d1c7e98e6d0376415a1a3cdc31de90d061fb832da7ce03d2194d3e7149d04f627387150b3a04f2193c6b5270904862a2963309ce048428643138c4e23341e89413248a459a187c69902950bf680e8f87035242c217dc251153e1fa2179d05f1ff10b96005873a85bb07dcae042cbaf52229a156c5b5055a3efc7da8fc2855b0ab48a1851b226d0ab67da9376854300bc013813918f10a167dd8ab51f5d0a0e19283c684eb14fc000404f8382013a130c4c31769094e1ed8c12848b26f40c4875c80170e6c005402381ee0a5a00ac015004508d600a8234847300549d24001802a0002119c01517b1086600a92d48423005477041f1802a2ff20f7c0151da5077600a926483b70054a0e4161802a05820dac0151929069e00a8bb6833700542f04191802a2f3a0afc01525a1057600a92ca829700540da4145802a2d3a0a0c01512d1048e00a89f28223005450e410d802a2c22084c01512d903d600a8a5a81b3005457240d7802a2e82061c015177d02e600a8af6816f00545ab40b5802a2b42059c0151635026e00a8b64812b00545ae4091802a0fb2035c0151521018600a8b6a80bf00545d84055802a2caa010c0151799007600a8b9a801f0054384400b81221cd439b800b001e00742b683bc803b003c005801d0eee01ca00ec7370e92003c400800b01220f342ae87350e721cac00e83b7077223a427d84f901661e1c2da85b119760154010819510aa50bc1e08771054634c401b805f016e00cc030806b24ae40cc24382870a0e161443b823d0f3901ae01b82ad0ee20f043a4855d0a56057c14395cf0f5601ac2808f230f3a211c084406b8b0a21dc431879d190e3c8a030cfd706d6417202fc295017200cc1b581e48043015400787370e6a002c048801d076e16d43c38749016623a41e6860315f61d24059856b10020a8c6988507090e14ac16582cd01020fac1b5945700420f0434b91e714f5015600a800f0e6e1cd40058091003a0edc30785b10b6a1e1c3a480b311d215ac400858b079a1ce4244819510aa50bc15183c1055a3e3c248852b059a0fac1b580210d2e479c0a297e12a5a4ba438a86f500a90076039800a801f002c048874900be0eec1db836d11d2003c0308010801f002ca15809107be1cdc39a874900be0edc059860f11d20eec2b0836d07721ce4395818f0ef215dc03086390c7e0fac9e9836b17ee0794b1f94b1229245f41659065071613bc7b38095003a01ac0078a7a812b005458e8a4b15022c6caf38a0c80d74b24280958280c315dc242809501a9017e915800b81221d2439a8737016602d4005877900520c9c474860f12c6088c110805f03064c3c39c872b014a10ec6b4850108ca00343db809a80bf490c3db80d505f5002e39b8749100202d439a80910166002c0c781890821002e39b87490e6a02cc005836711d215b4061400b802a)) (q (ReplayFast.packedGroup 6 0x1ea0d8006835736cc68e81ab035e36220d9c3af07fa14047d78ff103663aea1fecfad1d7206cc7f743af9c423b6c0d98ee4873b590c166857882e322b4048404f809e05c21a9c09116f10be60ca82912cbd0a6e221914a85130e64069425f83de0ff4507423599263df40dc843c809f12340274163927a058a10bccf91ba1013e0278e39035e3d8a028c2f900a107fe05984cb021905c614d898a82c30bfc03dc00d061e08d40b095f102e65b3412f83df237627943a5826f05720ebc073839d051201ec514817f025a061421a81ff006601bc069821708a205c46cc840b27b60b8c2d482871a3a0d4c0029458873b0f7c0b0825f075e0ae411a95f102e65b348dd810b13ca1d2c1b6839d01a61b8c0b88ae12c4216a410b80c1030a060457d8be9090a35a21cec3df02c2039c1cc423582c257c40b996cd07be56240b88a2327b60e740c09509091216a411a439d8e960584b6695f102e605c41ef848904be0c3c15c80e705c616a410b9653170905860068811002605841768325111a05a45838b292e9e2d0a0b0c01302c204340b084910e1a204400983df04be0c94a4a888d07de05a418584790b2e066c380416189221c340b0881107be124c1ce88bb22aa5624241976912fe165c53144939022004c57d801309221c34b9f8afe8923026c19a849110222d1c3b5858111764874192888d02d247d44088349168d115e22b8b1c8923004c5854483864a4f541f783df2b121d849e182b4882b03d49e582ec867b05dc20042b78906192c0ce8197285e15bc2788e75009a0de41ba81e4800b00146aa902e853723e47b6414d800239d20a1c75d05361242002c14d028600140a48ce91ede20ec77d41bf856e0cf476781bf1f85024e20a80931f3e06fc7544491a9563d82247c40106f2016a246c04f03620714716448b9b023c3a243c583165912162838260890349dc17b42c581220b12237d3ef042111b6563857f158511ae04a8cbd114d11a633682010f890c5636383150d82246a230c39b07b628044a089ef2aa602547e64275879a09d202dd7b900b505e60bc805a88bf5aac02d445d9cee016a22cc8b500b50ebe1d7805a81cb039402d438f871e016a10bc21700b5039e073805a883b107402d4453ae1a016a226d81700b5112ebb7805a888f5c3c02d444596e6016a21fd77d00b510ee918805a887318a402d4435895a016a219c4af00b510beb85805a81f71a6407d4425aaaa016a210d03900b5107e828805a88373b4402d4419a042016a20bc91300b51046487805a881f497c02d43018602016a202c8ff00b5100e46b805a87ff5d1402d40438086016a1fdcbfb00b50fceabc805a87e35dc402d43ed8d3246ca1f5c4eb00b50f6630d805a876f601c02d43b1a90a016a1d6d7c900b50e66beb805a870f228402d437d883e016a1bbc7af00b50d9e436805a86c75cbc02d43598a62016a1a8c63100b50d2eada805a8677504402d4327a53e016a183d2a300b50c16930805a85ff1e1c02d42fb8d5a016a179c6ab00b50b5e353805a85ab1a9402d42d18d46016a165c68f00b50af6346805a857319a402d42a78cce016a150c66500b509ee183805a84f30bfc02d42738d5e016a133c4db00b50976270805a84a70c1402d424189be016a11bc6b100b5087e10f969c846729745288a4b241e2922116c0f50ca62934a39857f057108a67639247209d089e2c98f80843b167c4cc420f801a2d42032c23f00c908160068b3a838f003458e41c3800208ca027c1c3009d05c61ec83b082ab003404d414b82ee094a09fc3db073103fe07f83508007000c820412385f23f9a08bd1b9080503be0a6823680cb119403240c5864a2ef2055c2c304cd0286394890680b7016c59340958cda07f4165408f86e61cf409f88ab11760c9a03ac3f50625016e0068b5f00b61c5403a80952e7e2d0203ac075011e05dc9f38a5680eb2b340068b5f00b61c542ce83f5012a01d450c83ad0ecd01d60068b5f00b61c542ce808f14ae00345af83f5012a0c4c3b38a8d119a1e44ba880751609023e58b800d16be023c02d809507ee05c4466916f277e23443f682570d120aa406582bd041e0e942008a8d289a052a02dc05b1669023e0068b5f00b608b404a8acd0f8e204454695e7143101d63d6878080bb0e6c139405b801a02545af805b151a01745a096bd2932527456693d118be2c1202ec05b151a00345af80951992165c1e683d107aa2b3450c89ab0026097434483b680b700345af80950f922d042bf84e90b2e45945ad85532dd5016638d86e7101a1394578404d80b2013475481ad21e101668188e61038a40da02bc70d0e2a2cda026c1b12ef10026a0b82ec800f02440cc4005829a054482a400385a201d4001930f27ee0de4657838700ea0b44001837901aa00a4069807f045251841bb9355261e0f2c44e804d000a14bc3db9112800b01d4168800306f2035401480d300fe08a4a3092a5261e0ddc9aa83cb06fa227407780570a86023ca178ccf0a6e17b410283f08007015c2a180ab01de01d416a82d106fa000c1508513000e59dc113837700ae017402d804d018a00ac04e81c706b20fac1fa89a1024627b44ea847b0d0605b42638fe3107a2544032400380ea089c10e82d106fa0b5415480ef011e50bc002800300b60134aa980590056027422790bb1e76) (q (ReplayFast.packedGroup 6 0xcd43a84023857a1a1c41f84c708621fb439f83f7004601ec088827104a2051415d82e70759008e05a90a311710046165827907860c12000c001000a168417f858b0036004417f80050b6200042d0858b009a00ec1e682750a7e01140118b0d15f62b0c58f829723f611dc468938f16465f141cc8a4c8047160c011404d80ae230445d915524825da458a8b0d163210fc587403b807601165839751165100ee8ae8afb00472be457e854523f6233c21f885916f9004600080050b420bfc2c580110037015413f80b305da47ec4678859087e0574424401180ae004457d8b0715f22bf437684e70a8a1fc41b98361011e142c1e6885910f210fc1998315133a2a62008c05700222cdc58c8b290de65e32008c6eb06e64bec45d915524825da45868b0f087e2c52000c0011022001400685b105fe0e6400287b708022d8c2d685a102aa00f41028b2d0b065b62000c0050b42162c3a4800d143e00043e382ff16c6004400d856d02aa071c01e82050c4a172c140875108ee333c46088bb10b2008c10388488047008c574401b801a00043e382ff16c6042c50f80050b42162c3a48155040a18942e582810ea20c7446188c111761f8c42c801b0262554c4009393032a0d7c57480a90729006e8c281c7007a11dc0aa87c7001a006ca1782ab137a160c2008ae92896008e8888bda803700140e3803d08ee055439e85b10f8e042c0cc819506ae0fcc1ce820f050a24cc2fd82710352067c451801e80030bfc000817700360044011941b032a044c03e948301a5008e00081770022003401182ab02aa121c01e4023800205dc00d85790db21b440068b6300e600142d09539010a0de49a5832707e2055401e8205041e17ec40b8bda803700040bb807307de001400685b1083e0b9c1fc8b1d14ba003450f82510c7e11d400285a10b16032c34593870fde4924263843107ba081a000c00d05fe2d8c00285ad012200042d08155007a081459685832e5900462da80058e9200143bc81d32bfa00a401680110036013402780230a261f2427987290f8247748de8001025e01140078639030606041df83c10bbe07dc47a8351074615441d787b100762bea011c023009f006c0028453030252da011c0050b7a16ec3bc802d2952013400d800d0052558cafe804f070e10b4030805103ea23d40ba84010246060c20087b70246024c0bf802280a30c8453284e300a1018619083e5057207e44e08242809f00142dd8779005a52a4026800d002200a4ab195fd03a60004097804f030602442ba80510db2100413581050745013e04984012896113c28b8b1f09de3c7a026c0050ef2074c00d8811029605dc2bb85750da216f431c86d903aa00b4b5e94a9094600440bc804d2e76107a026c32b070a0e8ca9a94b080370c3c008c00d000a1de401681d303aa004429f801b29520e2c8dc80f90a26526417f91bd0c5e154c628817f0002060441383ed0f62002c57d808b0077019408e401b8ef2004429f801b00020c840058a2906b607f47e6401b802214fc00287790052558c04984010e3a002c1354011800a1de40149563005a57f41e68183031e0634a5b949d0aea15dca54863905fe16f4005801b059a0134008803b050a07040db8d8b19aa394a026d55b28f5006e0ea82dd046251ea008c05107de0bc41f382cd170a2bf457d85bb007a06cc5d7867b0e2a141499f8060800b0044002801b008b47743bc84f30779006e1878005026e1de401695fd23ba07a462881170d75004600291dd0c96006cafe96bd0ef20034a4c872909e61f2417f800f077a04dc8e480110b7e1544022806f225201340fd84050176112a026c0010c9602440ce8bff056e50bc2478d2c808b01fc0828352802316dc21c4005801a00143bc8029008a0354008833d009d00160228779000a00a406880f30b7e0134040855b00161ccc135406dad16051cb20403b84262bf2002c7792d620014022877903c228fc008817717d20134afe80011cea061c04881891ad25814082828d03560f3c020842d012e0982002c0450022013c3bc826300521d2408580f7000a5ac41cd86e300da15c4801830f071d0016022953b2bfa03dcaad8287065e2fa40278779005216dcb5882212c160b7c0fe86d9269a15cc79b83cf0562388c130965f007606ac6cc8495007a2bf42ce80052a8d03deafe87790052155c022804d0b7e5ac411081f506a20c3c38e800b070901363bc8029010a01f4068804d01ee03ec1cb816681f757f43bc80290aae01f40688d6900222fa4042816506ba0d7c0c48a3f03fa06ac1c2842b0db209849a680978a0e025a07bc779005201f4068804d002205dc07b855904c6000418782211cea016c13c809081ef1de413185bf02ce002c18782d104e65862026c01102ee061c096814c808b554c0268779005a55742df800d01ee10043bc8029102205dca15804481ef1de4014802d027601f4068955d0b7e01341bc836d04c65ac407f877904c600b40268029027601f4068955d2aa616fc1bc837506da067407b80fb04e503fe07f80f7879e016cbc885e3061d013600695530ef200b409d955d02ae16fc1eb802900fa034404295fd24561edc822804d04464d3421380f70a7901360d2922b147e078c6078001009a0624048844b0e0e56ba1fec3350ea50ebe78a808b81162bea0d7c3d10385) (ReplayFast.packedGroup 6 0xc3c009803f00a619ec588865300c62a1c1cd8b210de604a44668791002e25dc50983cd13de028a020c013158e017401f865300e62b4c0248ac500262b1c33d8715000a162ca568275079a014c23f838b054a01045648fcd15b101260098051158d004e0368013007e194c56185f71581004e024803f00a6004c04d867b0ca6165c02c857f1992025c43583cd07de05a41414059a14e2a0c50783d52bce52b452687130265012601f809b00920f6c187871b09720fbc2cb8b9d1396233490687a900b1026e187803f001a026c596857f0de60124406816908ad026e0068053116e287c01f8a9322da0034549809b007e22ec90e93e702d20d24b738b2c8137003402988b7143e00fc1ea86f514ba479412895e30fca0c3c4818b50809300340248b1d0aba0b8c01f865301e50126006855d05c60954029803f0ca60124080927d101602ec46888cd08f622dc3f6879105c2283c0b48887271209941f793d70459012601f804924fa2a0c01f800d04aa202c466879124fa014c009916d141d01260298013007e00342ae82e304aa2c3c5088a8508f61bd48b683d50092230c43381690d7a2e441944073807e1bcc561406d801a0e94029803f0ca6095403680bf00e606bc2c68b0d1626086c04d8475008101ce8cc8072817f01cc05f91988093012435b86b3240a15a2024c97710ce012445d40bf807e01cc07b86530b2628d423d806d04de09541d2855d00a61cf41e681af0b1a097c86d85c113d62a541d5982f0bf229341708b25017e2c7c38c829a81ef164c23d887111862344c1997490d7e1acc2b483a712ed01ce01f8b1d165a01cc43896d480e7014c03683a500e608e42c68b510b8200fc86d83cd163a11ec06082550ca61cf444189eb152a093c52e94bd017e079c26b96810bad026e39e88c3117627ac90e83ab2c4d01ce58e8073007d01b601f806d163a0e941408073965a194c54b406d807e194c8cc83d3141a164c51a8a0e80a700340294063a8ee22ec8aa820880a7018c02981ee80c700f401f806306922202031c03f0ca600f42c1947300a62d1c40e88bb22aa014c5ce9241167e512c4fc4053807a00fc028805d000a162c0318b0d301e014a031c03d00c600142c5805108ee132c13e806d163e2934c12949111a22c943498727061901b601e803f00c6132c13e80050b16014437997510b0622ecbc69155149e4904a258b3280c700142c5805d00a22c745968063079a09d429f8281007e291cbf74063807e2c743ac88c3107e131415780cb0862081c8da8a5c80a72c749198b0e807f03ec187803f061603dc02985c10b86051405b866d0bb6108ca998073043e15640364053807e0c2c031806b0166003404d80fb04fe19ec07c88112906044402980f481f302d409e805481ef02cc006809b01f609fc01e81ff08ee03dca4880b681ef07fc006809b01f609fc38a80b3007a11dc10e944b01e9018e01f830b0166003404d80fb04fe03dc38a830f0f8e02d428f88d1107e018c08888d9007a07fc23b82af043a10c40da90bd01e9018e01f830b001a026c07d827f0e2a02cc3e380b50a3e233c42c88d100aa139c07b830f00a603d4031803d01f205142fc944b016d03e613f866d0402051c1d08559025a50dc8048131036a148a031c83f0166003404d80fb04fe03dc157944b036900fe006809b01f609fc07b87150cf60c3c01f805501f2018c3a5813f01fe00f498483ef130d03fe09f83db0e9623747e6846908c1018e07d827f09da003404d8715016a08440b68227016501061f28a23125e010201fc0fb04fe003404d80f70cf601ac09380b5007e22dc01e8479064a22349ea816907de018ca5a403f80d60444006809b01f609fc09380b5061e02cc02980f504fe1c749f389e7064a0fe48b5803f016d03ee006809b01f601442cb830a81f703fc07d80b500a20c2c1878553001a026c8cc96eb03b503ee02a80fb01fe0444006809b00a20c2c5ce88d1119a1fb490680b32c8e4f5c0b4832c81f703ec006809b020a490405b821107ee04364f380f4820b003404d88cd241a015427480b308f615a40b48341042103fe07c80fb80a20c2a07cc00d0136165c02a80f9116e02ccba080b481f30154006809b0b2e00f444c8871107215740cd830f016607fc4b981ed082633dc0a240f78b16163c002830a81e728d459640bb961a49f458e40738dfe01ca04fc16d016901762d18004807b00f404f810d00ba15fc57d405d813e043402e8ab922ea2be204fc09f00022bfa02ec09f02c2017204fc10d00ba027c1f789df27de29fc37a958927ce279c1e6817716062bfc389859710cd027e57d810d0cf6027c2c58097000a2bfa04fc10d0de601744e58a09079a14fc57f40978b2e604a02ec05d0b16001411d405d957e043402e816d278a5b9c57d405d957e043403a8abf021a1d8457f8a7f0f92000433d801714160f949c78b010c0e17e4583805d1605024e0af807f0772170c3428093012e0bb404d830b02221c342cb84790cc643f204bc093066a3dfc55c876b0b02230c90c8025143d024e53f8f190219023ea5c9835013e5792045c20b054208da042c2f30585020681690d503523e4203fca4101ea0f544fb40738e320b9201cc03700723b0477e81ad1c31019602b978a80c35a340ce40518b420012027c4110001011621780008077)))) (q (q (ReplayFast.packedGroup 6 0xe3417482eb08aa55ec3df81ca8033002c185805509d2055417f82ed0e1a002403586ef0032165c76f8125016e066c4f38267016603d420a847b0196008c468401980160c2c02a84e902aa0bfc176800900d61bbc08e80b50032066c133801d289602dc1cc8edf2772076c088855f101e4d8a00ec00b054e02d402a81550e1a03d40a686892ec6095c38788d1016e1fb422f401980160bfc17681550b9e02ca00ac00b06160154274815505fe0bb4004806b0dde163c00c8edf016e1c9ca258445002a053200cc00900d60c2c18b80b5002b002c0aa858f0a260bfc176870d003a05542c787630ffe1a2408680b68013002418580670012005406c8018802b0054004809e803b233c005885905da09fc02a843f036a212200cc1550166164c23d90c6802b002c17f80090032019c0cd826702aa042c3a5831f07b65d0c00a808d119e23344278879241a0084019806f02d205bc2b4801d08ea0fa4444811b012a017a037c00b0db20f6c18f82a70216221c250864128ce206c570808f025601da019c00b0216002400c806705fe066c0108155002a0234466920d119e21e442782a704ce5ea4ba180d507b6288c18f874b0d7203fc46e801d02d20a2ca3786e3021e00ca00ec00b02aa015c1538569044e11d4061801d01ae12a437681208043139435c802080bf002c0b482a700120bfc219863d030a0af40ad84e50ad211ec0d380c30bf6017a019c00b01fa0f6c51182a704ce5ea408583a90066181447e837d095231341cb806f0d72280420380ff031616fa06cc4e900a9023e005828f046d019e005800905fe019c1f7800902aa11bc1f7810b029a0f6c1f440678016055409f801a8033002c004815502160bfc2cb801900ce0f6c04688cd241a4eb40bd816927124f9c1a680b9011e0f8a05cc2ab0b6a0bc2046c155278603d41e3814280cf002c0aa84e90ac60bfc05c85cf01b1006602a80098016066407d859702060bfc00c80092e86019c04684e922a245944669394811b03845948fc7141d019e00497430b2e15fc0cd80e11652283c526866104a2002c9f088d10fda5d0c5268689054e039c22f8066801300242bf846d052e4662004c597011a33242749165001102362cb80e1197100660cc80fb0b2e005c046801913c60e0a07dc199032203ec0b680bb2e9e006407b8147028a330a0c8c199002e06420ccc00b05fe2d0c0a581030dd61c340cc9589033e284c56b8af51176455402c419f8016040c0cc82b906c609e41d8825b007a0a7c0f38b2113222cf20ccc14b13f21c340cc808d271e294459e93292e8d0666005810303320c74b0380e7142619840a589f90e1a1bac0858949128a2944588974704a2167c46888cf1fda1fb443c938705d20bac0cf86b91112046c0cd84f7110e02540b48b3d039218342e6419f80165d1c46880cb0b3e0944344866101fe31ac7649161137211d425a803d08b254cc7614199942619840a589f90e1a1bac56b933f0d1229420b3c57f0175040e1f281670206064607b86610176051451a81c68207002c0b383e505fe064450d870d02064d3c507419182ce0f6c1e681910dd62bd445d915507662b041e6919902cd0646005816707b60f3417f9199159d05e64c681c682cf002c1f28a1302960f3417f8b430e1a1bac57a88bb22aa01640a5414382aa4f8490d80c28237042c44481cc8083002c15382bd0be20894020811a804315740c884e90041043e4f7846a819b50bc0c48142811b059c00c84890335006600b800b05720f94085803d01820d8c2c68019089a099c0bc820327ee10cc1218127020a533447e86370b7616d40bf808d06220454087886103b214e43938b15038e43e46b38eb322324474889922d019905e600b83e5073d059e0b38175801600020b3c00b088d05963b493bd08b50586180845c826b594c2394093826a052a006c00d01250046006801082bf0034119415d801a123a00ac00d0029053600681dc829700345a34147801a0a020a2c00d069104fe00681f0827b003415a4133801a0b4a096c00d05b104a600688a4824f00343db4123801a0b8a08ec00d02bd045e00689b4822700345ac4105801a1002080c00d16c503fe00685a881f7003456940f9801a2a4a07bc00d143d03ce0068bb281bf003453940bf801a2ada05dc00d1659028e0068ae881370dac02d4097801a01fc52580f514ba1fc452c4073801a283454080b32bce2c72036c9e7162901765f4818305e1014e0068a5c8093060c06f924e807f0c2c01f8a6700f62b1a020c3f12a66109201fcf7f0615005e005816080271b6c37288db0af1002e020800d002600fc024800b168e284c543916d1176455400b89f92896017200bc013001600fc0068b470082284c0248a8722da22ec8aa981b1621002e00b830f00a64d94a15800b0da216b42f1406384ea3dfa02ecb3f0e260166bb48b108093005c029810b00820c3c07f839b03d5010600b88b700a5005e024800d0082014c187800b000a16c42d69367002e0a0450f80591176461402e947b22ed01763a481690ada4d8c4938a9280b3014c024800d000a16c49b38017143e010401f94051659005e0298049001a00142d893670b160954187800b008200fc00b83f500ea27ec506981b119a283c3c886f312ee0f3438e831d276a0e2c1529784809300340208013168e) (ReplayFast.packedGroup 6 0x10641ba81e506f6107c19781d50b6a16ec0c1818f11ea106c225803d0122320c3a5804301a60014053812301420e442208634801f003c01485bd004900a600781d5000e0034025832f00520244030818d0612091c06985b5030606f411a40258016001c007804b065e00a404883ef03aa0184b9d8309048e0cac2018087031e01941e682f30b6a0114069801507fa230c45d9155027a00940178139066e048c0394025801604f402294a911fa144c02f803d1f2e0092014c00b000e003c006804b03aa074c197806f04b2091cae881df061216d4014802d009e562410a91b902fa076c6968fe5059206ec753406f8a9a001a036cd591c4d01869ac958880bb049c08290ee8097002c0ea81d30572005c13c825300ee049c1a882890016357416a85b5000a447c46f81bc8057005437a865f25f622ec90e91f5004f052c19f939e801f002c013800700ca0034197802b00c20174036874b00f64f9cb319539009640b48298fd31cda08fc0a8872f0372011c81e837912f60ffc258800f0192031c534404b8016009c030800700ca0cbc015805d00da01ec9f396632a721d2c006806f1d3a395c76591b1047e1cbc0d18eb106f225ec1ff8e830962012c0078d9d01d23b1c13382fb05ae2422007c00b08ca003a037c00b000e011c0d681a101b63f847f48ff7047e0544397846506f225ec1ff84b1001f18642e8800e80db002c036827900ee049c7f4903d03423ac2036c09103b63a9c7f281a120690176005802700c200ac003800d065e017403682f305aa01bc041815300e21d24000847f02e24d244c2825880e3002c003800d004e00ac030805d05e60b5403781532d4203fa037c007022a04ecabf851300a236441ee88df1a6a31a46bf8ce501b61cbc258899a80db002c1394061801609cc2df405d801605dc192800700ca01ec006832f01fe1ca409b805d04ce09741208dcd07020eecb468bfe80bb002c0038177005603fc2998729084a14b435c813702e6009c00682f300ba0184056806d04d2537a030c00b004e00ac0bb8173000e03fc09b853305e6017400683bb00c20614147825880c30eec003817701fe04dc197806080db009c00381770056019403d80ff0a660e4c6c88729064a0034197822907920f1408f8d8d030e368c1a28cd9133e4a1a02ec00b07f203940b0813506ed00ae980800b239e09e419793e7012259fa013c00b000e0cbc0ac8027027215440978301005603c4a848c028057002c003802702b2154418085290e5210942938051069e05a42db80150a222c440e381450fce3b3c82b81ad02c9009e003955d0232009c016815927b6554c006832f0522065c14e82f92ba2024405e9177068a4f9c65880ff068d0036005832f05fe5bf2003c00b00560034003832f05fe48e4a8181d3014a0dac03b9659060e023a015c00b005600340788289001a001c197805d0122076c00595d921de3e740d4903503a60bfc91c405d80161d2c042402b8016001c006824b065e097412082fb00564a94add841d04f2024402e402b8016003400382410112097426c8267065e0aac052807716f20eec1a9400d801a16c4006802b0b7a2fa2006c02b017200ac00680a50b6a06fa006c00b000e00ac20c806d05fe041403d800d0b6a01ba006c00b000e00ac20c806d020a05dc1dd832f05fe01ec19d836f07de01c4a808be903025cf420d8123001a4412038c5ad0b762fa2036c00b0136103a015c00b000e0cbc17f950325fe002c040832f000e0bfca809503285e034c06882cb28960e649f3802b00520edc11b809103b641e4224803d05420f8421481cf0b7616d415688e117965bc46f8853904ee04ca02ec07111ea065a003c00b00ba0204003806d05e60b54326837f1e661b54163897c810316c42de95bb059d001e005808100ba0cbca17841b000e4fdc06a80d3032a009c03e812e800f002c02e832f07324f9c04881db000e3e747f281cf036e5bc2040c00b00ba0274ab1942f261e01141cc800b00ba027419782c52b12010c1fc81870f56020417e88a9068a03bc04c81a904ee3dca036c84306620dfa02ec05d00da0cbc0528077011a023e04881db2c7502360528be907f201be151800b065e0bfc037807e80bb002c036832f0b6a02e4002805d037e05fc12c80770f56574471983071b5101de005801704f20412036c06d0b6a002c036832f000a0174178818102fe085412c85bd0b76108409187ab029d01b65f49665170e16b4036823d0dbe002c17f806f05ee1fd43fc88030f9a0744ae4905280df0aac0b480a507de162c19782a9020a01ec1518177007e00541ea87e7277a03da036c3552059019e1ea857f141d017e005805f0e7e019459b82ed1632014437a8687168611ec9078593007a019c03d8a1b0cc20f548b694ad11861af48e680e514b1019e0288b430b260bb456782ef0625019600582fe80bf002c17f810080ab057c07a402180ca25fc9208021158100ce2c0814a804b03dc0a58113004a014a011c3391e5d00860368a4a803b2414471401981e602fc14c8a14802b002c00a805502aa0bfc176870d061600240358019062e0c6405a80170222165c00e803d0e425d3407a868113ce02da00ec00b02aa165c17f82ed0e1a050408480e501ea105405983f704a2032c46888cf11a611ec42087ed107e21e43e193871c6a)) (q (ReplayFast.packedGroup 6 0xc01e800d00660552006c00b007a003c002800305fe001c03d832f00220c5c01086f50b02197c47b803b11760034a25833f07ea1472006c00b05fe0034537870d292d00860078005002900460078005002a002c00182ff000e01ec01e800f000a1604563400f8016000c17f800700f6162c2d88399001e004401e8001002a00342c0865f029656141898a448023001c2d8800326ce0054008801f82ce052a008c00b0b62001c9b3801505fe01ec008801988da000a008c00b000e16c49b380150732162c17f807b024e0c4a007c00b000e16c41cc858b05fe01ec080800f062e038a007c00b05fe2b3a006c14d0b02024a003c00b065e001c00280010b6a16c42d68489054e5ea4229942f001e0b2c02780e506ce105c1db82c104da02440c280cd2ba200e473e8ced001a275c72d80af03ae06b4749400f8016001c0008453285e00142d685b50b16014417f800f01ee044402b8075140a283c4fb80211436283450881770a8a139c06588cf1cd6274472a400f80160004002858b00a20bfc00c86f50cc245b446188c10fc6216400783590cee0af40088101040a071c0898437109202ea00cc00b000a162c02882ff005d004602b94ac801f002c133824f28ce45e420c40078016001c0018015065e02440078581007a03942bf8a0f002202ea007c00b142645b445d915502960bfc5a1870d00b1001e00a800f2b120064509916d117645540034019806a000c2bf8a0f0cc245b4461801100a609440bc4011801645b445d915505fe165caf38a590766292a007c011001e041c07b400f802a003c001857f01461bd418b816d0431003e8b688bb22aa0064154800f003e165c9204019a2da22ec8c288bf0b2e579c5224011802a284c0a58ac7001f45b445d91852efd001e0a58b1113f2606a001c00b001e001c001836d06e20044133825d003218ec32486410156000416d829300a900660058007000600441b8836d04ce003c197843b254a0a4c011801904ea0152011c00b000e000c1b6800f06e2004421d92a50526055c1a8824904560da41978023024e0244858909320e23ac41378a3b01ba0bd2011d2a5018a0f2c2d880271b890046005800f0006001c1b4837106da0cbc20c82ff0876540c008841b008a00f401180c5292a0f2c1e68169263a00942c580279bc60c0c02440258016005437a800706e20ffc01589ff0051008e0058003001e0cbc003815705fe0e8c12484190022112c1b68371087602440ed80188023002c001800f065e001c0ab82ff07460924a80836d06e2106421d83690792542409382932162445c758909320e2118c0758a3b0fc2212c26984bd06460e2488f4003800e0cbc8e4800b0006003c0038023004a00441fd95bb27cd0046005832f01220044add942f0b7a0652012c00b0046001cac48025002250bc1f540258016000c12e8267004d008e012802d024e0414011805c805b002c001825d04ce005c013c5bd16f10096001800f065e009401383bb0b624a941b24027865e003c0018025064a0f7c95288eb004e16c40168de3037a07140c18e6c805b4a942de8dc4804f0cbc45487ab07021ca407f8123223d009600592a50122049c082826f21624354077924f207a06f42d9911e8007002c0078419000600b40188027003207cc01240318016003c001802d08320f34a4a81270047008c86a402d8016106419782a9073210ec78d87ab0916096420680eb0122018464884810689009e005800f002a000c17f8419065e0064012807b064a0f241e5841b02d2060c01e80270f5622a41a281b120fe00a64fc814a804f002c007800302d20ffc252807d2d424c741498128804b002c001800f065e0244093826f069642c486a911711523cbc07782bd08c6241414a8149249e424c6fb80ed1fd10066a4a805c8007002c00782ff0832001c197837919ea00a40ae805b00f6000c1179075003201fc85490cb1e4a39f47538d1908c600dc0a48f3e8033002c003800f083200a40ae800306f208bc17f807b00b60cbc04b40038016003c17f8419000e0094014815d00f61d2c1bc805b03ce33d41ff837507de107c09883cd0776000c3b88c91032a0d3c054858b004e00f422c801900a24d94272802d005f006c0aa402d8016014417f832f07fa230c46088bb111621648aa81650202081408981c70e22520439640198016104c2c581e705fe001c197801501fe0ff49ab8137027222ec37091550bb205940a5801901bd009e00582ff065e1224000801500561bd41fe865f1186230445d88390ffa48748aa80270dea126c931888102d6118c35f86c70ece0d0c08b879e8007002c1e6800f05fe106400380250052057403d837919ea0ffc1bd83ef065e16d42dd818f000a106c00a803d0dea0ff432f88c3117620e490e802d0cee00bc24e847914c2051487590c52282450c637800322b601e4896402f8016005417f814b067e4cfa016c00b001e106c01e85b5000a16ec003832f046e022c1508031005a0834a54808729260cdc5c28145162100a60058379005e075403480290086034a017c02f285e0672017c0290776180a014c00b065e00ba012c00b001e1064003832f04b21034012802902ba00be048812d069500a6005834504b2003c245800706f2010c1dd81952a12118c036804703423f847738037175900960058379049a) (q (ReplayFast.packedGroup 4 0x4c8bb8127020a1b6420484fb048a562c400822300820072001c00b000e002400285b5001a099c022942f00a21f1c0018367020a2a8a001c00b000e0024002800d04ce011405e856d030a000c20b83b506fa0e5c15f40038016000c0038009000a16b42da800d04ce0114a1787c7024e041402e90311e3a064c4ed80b0801b001c0ba8008800f002c001800f000e005c0e18a7901f20004006400f8016000c0038017038629e407c826726ce00368cc8a86800f002c00180f900d627ec330800705fe2a3c01d870d11764554bb48a80800f000c00580f900d6018c2cb82ff151e1c349a78a828007000c0058007065e09d400a82ff001a01ec00c40038016000c003832f04ea005417f8067007d003600383d10029001e00582ff065e001c0078005001a099c9a480c1083e11f4255801504f61bd4008801f0b7e11c42648405051a15540ac95cf00ae033c1f795eb0016001c001800f05fe001400a807b08d9007e0058007001a099c9a4841f04a609ec15c863f0732191c382800f000a005400180c109560bfc03d81d3024e041423381d9003e2b7c2bf8adc803f002c003800d04ce4d2431f841f04f6094c06084ab03a6119c1ee839905fe01ec0938011001e001400a86f5062e466419f851c8023000c0078005003e0052006c00f000a) (ReplayFast.packedGroup 2 0xb00060f3400382ff001200043e38051000a114c223942f063616d42d68147052e006c02686f307160a94159800d137a0d9c082400d871650bc00287490ada06140ad82170a02058a001c00b001a099c003810b001201143a487c700a2001423f83d9285e16d4001818906ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33024 : (runProg 6 (evenMask 217) (s33024,get4 s33024 0) p33024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h78 h79 h91 h96 h103 h106 h110 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z7400,(R u1 Z6 1)⟩,⟨Z905,(R Z5078 u106 106),Z905,Z905⟩,⟨(R (R Z1603 u79 79) u96 96),Z5829,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u52 Z2671 52),Z6863,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u68 Z170 68),Z3778,Z7567,(R u68 Z170 68)⟩,⟨Z1101,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6134,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z6965,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z4251,(R Z7759 u110 110),Z387⟩,⟨Z1215,(R (R Z5592 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2149,Z6390,Z2149,Z2149⟩,⟨(R u121 Z2976 121),Z7089,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4491,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1389 91),Z5682,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2356,Z6678,Z2356,Z2356⟩,⟨(R u128 Z3301 128),Z7229,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z7434,(R u65 Z25 65)⟩,⟨(R u91 Z954 91),(R Z5127 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1741,Z5958,Z1741,Z1741⟩,⟨(R u53 Z2725 53),Z6893,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3827,Z7634,(R u65 Z214 65)⟩,⟨Z1125,(R Z5370 u103 103),Z1125,Z1125⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R Z2883 u64 64),Z6992,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4372 u32 32) u96 96),Z7797,Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6471,Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z7131,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4551 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1436,(R Z5723 u103 103),Z1436,Z1436⟩,⟨(R u112 Z2428 112),Z6733,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,Z7257,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,Z7461,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5195 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,Z6018,Z1793,Z1793⟩,⟨(R u117 Z2745 117),Z6912,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3876,(R Z7678 u110 110),(R u78 Z274 78)⟩,⟨Z1157,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1157,Z1157⟩,⟨Z1998,Z6270,Z1998,Z1998⟩,⟨(R u57 Z2922 57),(R Z7018 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4433 u32 32) u96 96),(R Z7837 u110 110),(R u4 Z551 4)⟩,⟨Z1310,(R (R Z5628 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2241,Z6541,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7160,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4606,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1485,(R Z5752 u103 103),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6782,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,(R Z7508 u110 110),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z5252,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z6077,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6936,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4134,Z7718,(R u4 Z345 4)⟩,⟨Z1179,(R Z5536 u103 103),Z1179,Z1179⟩,⟨(R u112 Z2076 112),Z6330,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2942 121),Z7050,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4457 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R Z5650 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2316,Z6592,Z2316,Z2316⟩,⟨Z3211,Z7192,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),Z4684,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,(R Z5787 u106 106),Z1535,Z1535⟩,⟨(R Z2610 u116 116),Z6830,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3506,(R Z7349 u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,(R Z7407 u110 110),(R u1 Z12 1)⟩,⟨Z914,Z5109,Z914,Z914⟩,⟨(R u65 Z1694 65),Z5837,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2678 52),(R Z6870 u110 110),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3787,Z7575,(R u68 Z174 68)⟩,⟨Z1108,(R (R Z5346 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z6975,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4263 u32 32) u96 96),Z7771,(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2157,Z6422,Z2157,Z2157⟩,⟨(R Z2998 u106 106),Z7104,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z686 78),Z4504,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1393 91),Z5698,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6714,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7235,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7438,(R u65 Z29 65)⟩,⟨Z966,Z5137,Z966,Z966⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z6898,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3835,(R Z7648 u110 110),Z228⟩,⟨Z1129,(R Z5376 u106 106),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6222,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u128 Z2899 128),Z6998,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z466 u14 14),Z4419,Z7805,(R Z466 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7137,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4566 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1453,(R Z5731 u103 103),Z1453,Z1453⟩,⟨(R (R Z2453 u79 79) u103 103),Z6740,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,Z7468,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u103 103),Z6041,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),Z6920,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3880,Z7691,(R u15 Z290 15)⟩,⟨Z1163,(R (R Z5515 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z7024,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4439 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z5638 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2264 u48 48),Z6549,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7176,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4620,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1498,(R Z5757 u106 106),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6790,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,Z7298,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,Z7522,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5265 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R Z6088 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2783 117),Z6940,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4142,Z7724,(R u4 Z352 4)⟩,⟨Z1183,(R Z5550 u106 106),Z1183,Z1183⟩,⟨(R u57 Z2089 57),Z6340,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,Z7065,Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4461 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1370 91),(R Z5658 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2321,(R Z6614 u110 110),Z2321,Z2321⟩,⟨(R Z3235 u64 64),Z7196,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z879,Z4704,Z879,Z879⟩,⟨(R u78 Z1545 78),Z5795,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u52 Z2623 52),(R Z6835 u110 110),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3538,(R Z7366 u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,Z7420,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R Z5118 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1706,Z5860,Z1706,Z1706⟩,⟨(R u52 Z2683 52),(R Z6878 u110 110),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u1 Z181 1),Z3799,Z7594,(R u1 Z181 1)⟩,⟨Z1116,(R (R Z5350 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1938,Z6170,Z1938,Z1938⟩,⟨(R u117 Z2843 117),Z6979,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R Z7778 u110 110),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2162,(R Z6434 u110 110),Z2162,Z2162⟩,⟨(R u57 Z3002 57),Z7115,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4535 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1418 u27 27),Z5702,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u15 Z2414 15),Z6719,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,(R Z7244 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7444,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5146 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5989,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6904,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3859,(R Z7656 u110 110),(R Z253 u14 14)⟩,⟨Z1134,(R Z5380 u106 106),Z1134,Z1134⟩,⟨(R Z1975 u110 110),Z6238,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2908 u116 116),(R Z7005 u110 110),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z493,(R (R (R Z4425 u32 32) u96 96) u103 103),Z7818,Z493⟩,⟨Z1291,(R (R Z5619 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2232,Z6514,Z2232,Z2232⟩,⟨(R Z3075 u64 64),Z7142,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4580 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1471,(R Z5741 u103 103),Z1471,Z1471⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6745,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3385,Z7269,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,Z7476,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z6925,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3884,Z7699,(R (R Z329 u79 79) u103 103)⟩,⟨Z1167,(R (R Z5519 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2053,Z6309,Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z7037,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4448 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,(R (R Z5642 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u112 Z2273 112),Z6557,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u64 64),Z7181,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4638,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1507,(R Z5774 u106 106),Z1507,Z1507⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,⟨Z3489,Z7302,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R Z7535 u110 110),(R u68 Z162 68)⟩,⟨Z1081,Z5290,Z1081,Z1081⟩,⟨(R u68 Z1862 68),Z6106,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),Z6946,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4175,Z7738,(R u68 Z366 68)⟩,⟨Z1198,Z5573,Z1198,Z1198⟩,⟨(R u57 Z2102 57),Z6361,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),Z7072,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4465 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1375 91),(R Z5666 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2339,(R Z6638 u110 110),Z2339,Z2339⟩,⟨(R u128 Z3244 128),Z7202,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z888,Z4724,Z888,Z888⟩,⟨(R u15 Z1567 15),Z5807,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2661 u116 116),(R Z6844 u110 110),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3543,(R Z7373 u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,Z7428,(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R (R Z5123 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1734,Z5869,Z1734,Z1734⟩,⟨(R u52 Z2692 52),Z6887,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,Z7618,(R u65 Z207 65)⟩,⟨Z1121,Z5358,Z1121,Z1121⟩,⟨Z1947,Z6186,Z1947,Z1947⟩,⟨Z2859,Z6986,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),Z4311,Z7784,(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z7123,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4540 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u91 Z1423 91),(R (R Z5712 u103 103) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z6725,Z2418,Z2418⟩,⟨Z3351,Z7251,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7455,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5166,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1787,Z6002,Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z6908,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z3868,Z7667,Z264⟩,⟨Z1151,Z5414,Z1151,Z1151⟩,⟨Z1984,Z6258,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7011,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4429 u32 32) u96 96) u106 106),Z7824,(R u91 Z535 91)⟩,⟨Z1300,(R (R Z5623 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2237,Z6533,Z2237,Z2237⟩,⟨(R u128 Z3097 128),Z7149,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4598,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1475,(R Z5746 u103 103),Z1475,Z1475⟩,⟨(R u112 Z2498 112),Z6758,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3417,Z7278,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,Z7498,(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6065,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2758 53),Z6929,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3931 u103 103),Z7706,(R u4 Z335 4)⟩,⟨Z1175,Z5526,Z1175,Z1175⟩,⟨Z2068,Z6318,Z2068,Z2068⟩,⟨(R u121 Z2937 121),Z7044,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4453 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,(R (R Z5646 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u112 Z2287 112),Z6578,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u64 64),Z7188,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,(R Z5780 u106 106),Z1531,Z1531⟩,⟨Z2606,Z6821,Z2606,Z2606⟩,⟨Z3498,Z7329,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3749,(R Z7553 u110 110),(R u68 Z166 68)⟩,⟨Z1090,(R (R Z5327 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z6122,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6956,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4202 u32 32) u96 96),Z7751,(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5587 u32 32) u96 96) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z6377,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7078 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,(R Z4476 u106 106),Z644,Z644⟩,⟨(R u91 Z1384 91),Z5674,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2346 u110 110),(R Z6658 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3263,Z7218,Z3263,Z3263⟩⟩,⟨⟨Z895,Z5071,Z895,Z895⟩,⟨(R u91 Z1590 91),Z5811,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2667 52),Z6853,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3550,Z7389,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,Z7401,(R u1 Z8 1)⟩,⟨Z908,Z5080,Z908,Z908⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2672 52),Z6864,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z171 68),Z3780,Z7572,(R u68 Z171 68)⟩,⟨Z1104,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z6138,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),(R Z6967 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4258,Z7760,(R u1 Z389 1)⟩,⟨Z1218,(R (R Z5593 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2151,Z6402,Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z7091 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4492,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1390 91),Z5686,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z6680,Z2365,Z2365⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7232,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7435,(R u65 Z26 65)⟩,⟨Z956,(R Z5128 u106 106),Z956,Z956⟩,⟨Z1744,Z5962,Z1744,Z1744⟩,⟨(R u53 Z2726 53),Z6894,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,Z7637,(R u65 Z218 65)⟩,⟨Z1126,(R Z5371 u103 103),Z1126,Z1126⟩,⟨Z1962,Z6210,Z1962,Z1962⟩,⟨(R u128 Z2893 128),Z6995,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z450,(R Z4384 u106 106),Z7800,Z450⟩,⟨(R u121 Z1271 121),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6474,Z2215,Z2215⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7132,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4552 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1446 u96 96),(R Z5724 u103 103),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2430 112),Z6734,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,Z7462,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5198 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z6913 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,Z3877,Z7679,Z277⟩,⟨Z1158,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1158,Z1158⟩,⟨Z2000,Z6274,Z2000,Z2000⟩,⟨(R u57 Z2926 57),Z7019,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4436 u32 32) u96 96),(R Z7843 u110 110),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z5629 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2242,Z6542,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7164,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4608,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1487,(R Z5753 u106 106),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6785,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,(R Z7287 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,Z7513,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z5260 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6078,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2763 53),Z6937,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4137 u32 32) u96 96),(R Z7719 u110 110),(R u4 Z346 4)⟩,⟨Z1180,(R Z5538 u103 103),Z1180,Z1180⟩,⟨(R Z2079 u103 103),(R Z6334 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2943 121),Z7053,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4458 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R (R Z5651 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2318,Z6602,Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z7193,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1536 78),Z5790,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2611,Z6831,Z2611,Z2611⟩,⟨Z3531,Z7350,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7408,(R u1 Z13 1)⟩,⟨Z915,(R (R Z5115 u32 32) u96 96),Z915,Z915⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2679 52),Z6871,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z175,Z3789,(R Z7584 u110 110),Z175⟩,⟨Z1110,(R (R Z5347 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1928,Z6150,Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z6976,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4264 u32 32) u96 96),(R Z7772 u110 110),(R u1 Z404 1)⟩,⟨(R Z1230 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2159,Z6425,Z2159,Z2159⟩,⟨Z2999,Z7109,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z689 78),(R Z4519 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1394,Z5699,Z1394,Z1394⟩,⟨Z2401,Z6715,Z2401,Z2401⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7439,(R u65 Z30 65)⟩,⟨Z970,(R Z5139 u103 103),Z970,Z970⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),Z6901,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,Z7649,(R Z249 u14 14)⟩,⟨Z1130,(R Z5377 u106 106),Z1130,Z1130⟩,⟨(R Z1972 u110 110),Z6224,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u128 Z2900 128),Z7002,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4421 u32 32) u96 96),(R Z7808 u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6502,Z2226,Z2226⟩,⟨Z3052,Z7139,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z712 15),(R Z4568 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1455,(R Z5738 u103 103),Z1455,Z1455⟩,⟨(R u112 Z2485 112),Z6742,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,Z7266,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,Z7471,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6921,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3881,(R Z7693 u110 110),(R u15 Z301 15)⟩,⟨Z1164,(R (R Z5516 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2033,Z6298,Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z7027 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4440 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1325,(R (R Z5639 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2266,Z6550,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7177,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4626,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1499,(R Z5758 u106 106),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6796,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7299,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,Z7523,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5266 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z6089,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2784 117),Z6941,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4152 u106 106),(R Z7727 u110 110),(R u4 Z353 4)⟩,⟨Z1185,Z5553,Z1185,Z1185⟩,⟨(R u57 Z2093 57),Z6350,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4462 u32 32) u96 96),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1372 91),(R Z5661 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2332,Z6618,Z2332,Z2332⟩,⟨Z3237,Z7197,Z3237,Z3237⟩⟩,⟨⟨Z882,Z4705,Z882,Z882⟩,⟨(R u78 Z1546 78),Z5802,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,Z6836,Z2639,Z2639⟩,⟨Z3539,Z7367,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z7423,(R u1 Z17 1)⟩,⟨Z940,(R (R Z5119 u32 32) u96 96),Z940,Z940⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨(R u52 Z2684 52),Z6884,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R Z7601 u110 110),(R u1 Z186 1)⟩,⟨Z1117,(R (R Z5351 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z6982,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,Z7779,(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R (R (R Z5602 u32 32) u96 96) u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z6437,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7119,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4536 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5704,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2415,Z6720,Z2415,Z2415⟩,⟨Z3337,Z7245,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7448,(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z5155 u106 106),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1770,Z5990,Z1770,Z1770⟩,⟨(R u117 Z2737 117),Z6905,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,Z7657,(R Z254 u14 14)⟩,⟨Z1135,(R Z5381 u106 106),Z1135,Z1135⟩,⟨(R Z1976 u110 110),Z6250,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2914 57),Z7006,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z506 15),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7819 u110 110),(R u15 Z506 15)⟩,⟨Z1294,(R (R Z5620 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2233,(R Z6518 u110 110),Z2233,Z2233⟩,⟨(R u128 Z3084 128),Z7145,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4584 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1472,(R Z5742 u103 103),Z1472,Z1472⟩,⟨(R u112 Z2489 112),Z6749,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3412,Z7272,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R Z7479 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z6058,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6926,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3885,Z7700,(R (R Z332 u79 79) u103 103)⟩,⟨Z1169,(R (R Z5520 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z2055 u48 48),Z6310,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2934 121),Z7038,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4449 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1329,(R (R Z5643 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u112 Z2274 112),Z6558,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3181 u64 64),Z7182,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4644,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1509,(R Z5775 u106 106),Z1509,Z1509⟩,⟨(R u52 Z2573 52),Z6806,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3491,(R Z7303 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,Z7536,(R u68 Z163 68)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z6110,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2788 117),Z6947,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4178,Z7743,(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),Z5575,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7073,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4466 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1377 91),(R Z5667 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2342 u110 110),Z6642,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3245 128),(R Z7211 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z891,Z4731,Z891,Z891⟩,⟨Z1568,Z5808,Z1568,Z1568⟩,⟨(R Z2662 u116 116),Z6850,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3546,Z7380,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,Z7429,(R u65 Z22 65)⟩,⟨(R u91 Z945 91),(R (R Z5124 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1735,Z5871,Z1735,Z1735⟩,⟨(R u53 Z2721 53),Z6889,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3809,Z7620,(R u65 Z208 65)⟩,⟨Z1122,Z5362,Z1122,Z1122⟩,⟨Z1948,Z6193,Z1948,Z1948⟩,⟨(R u52 Z2865 52),Z6987,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4369 u32 32) u96 96),(R Z7787 u110 110),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z6466,Z2207,Z2207⟩,⟨(R u121 Z3028 121),(R Z7124 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4541 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u91 Z1424 91),(R (R Z5715 u103 103) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u15 Z2419 15),Z6726,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,Z7252,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,Z7456,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z5183,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z6909,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3873,Z7670,(R u78 Z268 78)⟩,⟨Z1153,Z5416,Z1153,Z1153⟩,⟨Z1985,Z6260,Z1985,Z1985⟩,⟨(R u57 Z2919 57),(R Z7012 u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7827 u110 110),(R Z541 u79 79)⟩,⟨Z1302,(R (R Z5624 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2238,Z6534,Z2238,Z2238⟩,⟨(R Z3102 u116 116),Z7155,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u15 Z720 15),Z4600,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1476,(R Z5748 u103 103),Z1476,Z1476⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6760 u110 110),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3418,(R Z7279 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3721,Z7501,(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z6066,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6932,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3934 u106 106),Z7707,(R u4 Z339 4)⟩,⟨Z1176,Z5530,Z1176,Z1176⟩,⟨(R u112 Z2070 112),Z6322,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2938 121),Z7045,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4454 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,(R (R Z5647 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2292 u106 106),Z6582,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3197 128),Z7189,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4676,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u78 Z1532 78),(R Z5782 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2607 u116 116),Z6822,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3500,Z7334,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,Z7554,(R u68 Z167 68)⟩,⟨Z1093,(R Z5329 u103 103),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z6126,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z6960,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4203 u32 32) u96 96),Z7754,(R u68 Z377 68)⟩,⟨Z1209,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z6378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z7079,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z645,Z4480,Z645,Z645⟩,⟨(R u91 Z1386 91),Z5675,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2347,Z6662,Z2347,Z2347⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7220,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z897,(R (R Z5075 u32 32) u96 96),Z897,Z897⟩,⟨(R u91 Z1592 91),Z5813,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2668 52),Z6857,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3563,(R Z7392 u110 110),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z7402,(R u1 Z9 1)⟩,⟨Z911,(R (R Z5102 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1689 65),Z5831,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2674 52),Z6866,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u68 Z172 68),Z3782,Z7573,(R u68 Z172 68)⟩,⟨Z1105,(R (R Z5343 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z6142,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z6968,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4261 u32 32) u96 96),(R Z7763 u110 110),(R u1 Z392 1)⟩,⟨Z1221,(R (R Z5594 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2153,Z6409,Z2153,Z2153⟩,⟨(R u121 Z2979 121),Z7101,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4496,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1391 91),Z5693,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6690 u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7233,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7436,(R u65 Z27 65)⟩,⟨(R u91 Z958 91),Z5132,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,Z5966,Z1750,Z1750⟩,⟨(R u53 Z2727 53),Z6895,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R Z7639 u110 110),(R u65 Z219 65)⟩,⟨Z1127,(R Z5372 u103 103),Z1127,Z1127⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u128 Z2894 128),Z6996,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4398,Z7803,(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,(R Z6478 u110 110),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z7133 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4556 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1447,(R Z5728 u103 103),Z1447,Z1447⟩,⟨(R u112 Z2433 112),Z6735,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7464 u110 110),Z88⟩,⟨(R u68 Z1004 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,Z6034,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6914,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3878,(R Z7682 u110 110),Z281⟩,⟨Z1160,(R (R Z5512 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2001,(R Z6278 u110 110),Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z7022,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4437 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z5630 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2245,Z6545,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7167 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4612,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1495,(R Z5755 u106 106),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6787,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7295,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,Z7516,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z5262 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6082,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2780 117),Z6938,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4138 u32 32) u96 96),Z7720,(R u4 Z347 4)⟩,⟨Z1181,(R Z5540 u103 103),Z1181,Z1181⟩,⟨Z2083,(R Z6336 u110 110),Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z7060,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4459 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1368 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2319,Z6606,Z2319,Z2319⟩,⟨(R Z3233 u64 64),Z7194,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z4696,Z859,Z859⟩,⟨(R u78 Z1543 78),Z5792,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3534,(R Z7358 u110 110),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7412,(R u1 Z14 1)⟩,⟨Z916,(R (R (R Z5116 u32 32) u96 96) u103 103),Z916,Z916⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2680 52),(R Z6874 u110 110),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3791,Z7585,(R u1 Z176 1)⟩,⟨Z1113,(R (R Z5348 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1935,(R Z6154 u110 110),Z1935,Z1935⟩,⟨(R u117 Z2833 117),Z6977,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4272 u103 103),Z7773,(R u65 Z415 65)⟩,⟨Z1231,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1231,Z1231⟩,⟨Z2160,Z6426,Z2160,Z2160⟩,⟨(R u57 Z3000 57),Z7112,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4520 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1410,Z5700,Z1410,Z1410⟩,⟨Z2412,Z6716,Z2412,Z2412⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7440 u110 110),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z5142 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),Z5982,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),Z6902,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3841,Z7654,(R Z250 u14 14)⟩,⟨Z1131,(R Z5378 u106 106),Z1131,Z1131⟩,⟨Z1973,Z6234,Z1973,Z1973⟩,⟨Z2901,Z7003,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4422 u32 32) u96 96),Z7809,(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6509,Z2228,Z2228⟩,⟨(R u52 Z3060 52),Z7140,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4572 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1469,(R Z5739 u103 103),Z1469,Z1469⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6743,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3707,Z7474,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1018 u116 116),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1816 u103 103),Z6046,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),Z6923,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z304,Z3882,Z7697,Z304⟩,⟨Z1165,(R (R Z5517 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2046,Z6302,Z2046,Z2046⟩,⟨(R u121 Z2931 121),Z7028,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4445 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,(R (R Z5640 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2267 u48 48),(R Z6553 u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1500,(R Z5759 u106 106),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6800,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3473,Z7300,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,Z7525,(R u68 Z160 68)⟩,⟨Z1070,(R Z5267 u103 103),Z1070,Z1070⟩,⟨(R u68 Z1857 68),Z6090,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R Z6942 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4167,Z7736,(R u68 Z361 68)⟩,⟨Z1186,Z5560,Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z6354,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2949 57),Z7070,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4463 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1373 91),(R Z5662 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2334,Z6630,Z2334,Z2334⟩,⟨(R u128 Z3242 128),(R Z7198 u110 110),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z885,Z4707,Z885,Z885⟩,⟨(R Z1548 u96 96),Z5803,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,Z6842,Z2658,Z2658⟩,⟨Z3540,Z7371,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7425,(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R (R Z5121 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1720,Z5866,Z1720,Z1720⟩,⟨(R u52 Z2689 52),Z6885,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,Z7602,(R u65 Z202 65)⟩,⟨Z1119,(R Z5353 u106 106),Z1119,Z1119⟩,⟨Z1942,Z6178,Z1942,Z1942⟩,⟨(R u117 Z2847 117),Z6983,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4302,Z7782,(R u65 Z424 65)⟩,⟨Z1235,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1235,Z1235⟩,⟨Z2194,Z6440,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7120,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4538 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1420 u32 32),Z5707,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2416 15),Z6722,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3339,Z7248,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7449 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z5159,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,Z5994,Z1773,Z1773⟩,⟨(R u117 Z2738 117),Z6906,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,Z7661,(R u78 Z262 78)⟩,⟨Z1137,Z5403,Z1137,Z1137⟩,⟨Z1978,Z6253,Z1978,Z1978⟩,⟨(R u57 Z2916 57),Z7009,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4427 u32 32) u96 96) u103 103),Z7820,(R Z517 u27 27)⟩,⟨Z1296,(R (R Z5621 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2235,(R Z6520 u110 110),Z2235,Z2235⟩,⟨(R u128 Z3085 128),Z7146,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4587 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1473,(R Z5744 u103 103),Z1473,Z1473⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6755,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3413,(R Z7274 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,Z7480,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z5242 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1825 4),Z6061,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z6927,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3886,(R Z7701 u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨Z1172,(R Z5521 u103 103),Z1172,Z1172⟩,⟨(R Z2056 u48 48),Z6314,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2935 121),Z7041,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4450 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,(R (R Z5644 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u112 Z2275 112),Z6570,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3182 u64 64),(R Z7184 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4647,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1518,(R Z5776 u106 106),Z1518,Z1518⟩,⟨(R u52 Z2576 52),Z6812,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3493,Z7304,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,Z7540,(R u68 Z164 68)⟩,⟨Z1087,Z5303,Z1087,Z1087⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u117 Z2789 117),Z6953,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R Z7744 u110 110),(R u68 Z371 68)⟩,⟨Z1205,Z5583,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),Z7076,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4468 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1379 91),(R Z5669 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2344 u110 110),Z6644,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3246 128),Z7212,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z892,Z4732,Z892,Z892⟩,⟨(R u15 Z1569 15),Z5809,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2663 u116 116),Z6851,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3547,Z7385,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7430 u110 110),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R (R Z5125 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1736,Z5914,Z1736,Z1736⟩,⟨(R u53 Z2722 53),Z6890,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3823,Z7624,(R u65 Z212 65)⟩,⟨Z1123,(R Z5367 u103 103),Z1123,Z1123⟩,⟨Z1949,Z6194,Z1949,Z1949⟩,⟨Z2875,(R Z6988 u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4370 u32 32) u96 96),Z7788,(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2210,Z6469,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7128,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4548 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u91 Z1429 91),(R Z5719 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u15 Z2420 15),(R Z6727 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R Z7253 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R Z7457 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5185,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z6910,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3874,(R Z7674 u110 110),(R u78 Z269 78)⟩,⟨Z1155,Z5417,Z1155,Z1155⟩,⟨Z1986,Z6262,Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z7013,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7833 u110 110),Z546⟩,⟨Z1305,(R (R Z5626 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2239,Z6537,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7158,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4602,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1479,(R Z5749 u103 103),Z1479,Z1479⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6761,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3420,Z7280,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,Z7503,(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z6070,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),Z6934,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R Z7708 u110 110),(R u4 Z340 4)⟩,⟨Z1177,(R (R Z5532 u103 103) u106 106),Z1177,Z1177⟩,⟨(R u112 Z2071 112),Z6326,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2939 121),Z7047,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4455 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R (R Z5648 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2295,(R Z6588 u110 110),Z2295,Z2295⟩,⟨(R u128 Z3199 128),Z7190,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4680,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,(R Z5783 u106 106),Z1533,Z1533⟩,⟨(R Z2608 u116 116),Z6823,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3501,(R Z7339 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,Z7558,(R u68 Z168 68)⟩,⟨Z1098,(R Z5330 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z6129,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z6961,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4204 u32 32) u96 96),(R Z7755 u110 110),(R u68 Z378 68)⟩,⟨Z1211,(R (R Z5589 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2131 u106 106),Z6382,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2973 121),Z7086,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4482,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1387 91),Z5678,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2353,(R Z6674 u110 110),Z2353,Z2353⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7224,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨Z899,Z5076,Z899,Z899⟩,⟨Z1594,Z5816,Z1594,Z1594⟩,⟨(R u52 Z2669 52),Z6858,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3566,Z7398,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3586,Z7406,(R u1 Z11 1)⟩,⟨Z913,(R Z5105 u106 106),Z913,Z913⟩,⟨(R u65 Z1692 65),Z5834,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2677 52),Z6869,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R Z7574 u110 110),(R u68 Z173 68)⟩,⟨Z1107,(R (R Z5344 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1919 u103 103),Z6145,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2820 53),Z6973,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4262 u32 32) u96 96),Z7770,(R u1 Z395 1)⟩,⟨Z1224,(R (R Z5595 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2154,Z6418,Z2154,Z2154⟩,⟨(R u121 Z2981 121),(R Z7103 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4499,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1392 91),Z5695,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6713,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7234 u110 110),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7437,(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z5136,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),Z5970,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R Z6897 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3833,Z7640,Z225⟩,⟨Z1128,(R Z5374 u106 106),Z1128,Z1128⟩,⟨Z1969,(R Z6218 u110 110),Z1969,Z1969⟩,⟨Z2895,(R Z6997 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R Z462 u14 14),Z4406,(R Z7804 u110 110),(R Z462 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,Z6493,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7134,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4560 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1450,(R Z5730 u103 103),Z1450,Z1450⟩,⟨Z2439,Z6737,Z2439,Z2439⟩,⟨Z3375,(R Z7261 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,Z7465,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5229,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u103 103),Z6038,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),Z6917,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3879,Z7688,(R u15 Z289 15)⟩,⟨Z1161,(R (R Z5513 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2003,Z6284,Z2003,Z2003⟩,⟨(R u57 Z2928 57),(R Z7023 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4438 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,(R (R Z5631 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2258,Z6546,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7173,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4616,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1496,(R Z5756 u106 106),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6789 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,Z7296,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3730,(R Z7518 u110 110),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R Z5263 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z6086 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2782 117),Z6939,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4140 u32 32) u96 96),(R Z7723 u110 110),(R u4 Z351 4)⟩,⟨Z1182,(R Z5545 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6338,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R Z7064 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R (R Z4460 u32 32) u96 96),Z595,Z595⟩,⟨(R u91 Z1369 91),(R Z5657 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2320,Z6610,Z2320,Z2320⟩,⟨(R Z3234 u64 64),Z7195,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z864,Z4700,Z864,Z864⟩,⟨Z1544,Z5794,Z1544,Z1544⟩,⟨(R u52 Z2622 52),Z6834,(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3536,Z7365,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7417,(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5117 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨(R u65 Z1703 65),Z5858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2681 52),Z6875,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3794,(R Z7593 u110 110),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5349 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1937,Z6158,Z1937,Z1937⟩,⟨(R u117 Z2836 117),(R Z6978 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4276 u106 106),Z7776,(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2161,Z6430,Z2161,Z2161⟩,⟨(R u57 Z3001 57),(R Z7114 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4524 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5701,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2413,Z6718,Z2413,Z2413⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7441,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z5143 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z5986,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),Z6903,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z3854,Z7655,Z251⟩,⟨Z1132,(R Z5379 u106 106),Z1132,Z1132⟩,⟨(R Z1974 u110 110),Z6236,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u128 Z2905 128),Z7004,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4424 u32 32) u96 96),(R Z7812 u110 110),(R Z490 u106 106)⟩,⟨Z1288,(R (R Z5617 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨(R u52 Z3072 52),(R Z7141 u110 110),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4576 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1470,(R Z5740 u103 103),Z1470,Z1470⟩,⟨(R u112 Z2487 112),(R Z6744 u110 110),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,(R Z7268 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R Z7475 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5238 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z6050,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,Z6924,Z2753,Z2753⟩⟩,⟨⟨(R Z328 u79 79),Z3883,Z7698,(R Z328 u79 79)⟩,⟨Z1166,(R (R Z5518 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2052 u48 48),Z6306,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),(R Z7031 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4446 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1327,(R (R Z5641 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2268 u48 48),(R Z6554 u110 110),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3179 u64 64),Z7180,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z758,Z4634,Z758,Z758⟩,⟨Z1505,(R Z5766 u106 106),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6802 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,Z7301,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R Z7527 u110 110),(R u68 Z161 68)⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R u68 Z1859 68),Z6102,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6943,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4174,(R Z7737 u110 110),(R u68 Z365 68)⟩,⟨Z1192,Z5572,Z1192,Z1192⟩,⟨(R u57 Z2100 57),Z6358,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),Z7071,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4464 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1374 91),(R Z5663 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,⟨(R u128 Z3243 128),Z7199,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z887,Z4714,Z887,Z887⟩,⟨Z1553,Z5804,Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6843,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3542,Z7372,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,Z7426,(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R Z5122 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1729,Z5868,Z1729,Z1729⟩,⟨(R u52 Z2690 52),Z6886,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,Z7615,(R u65 Z206 65)⟩,⟨Z1120,Z5355,Z1120,Z1120⟩,⟨Z1945,Z6182,Z1945,Z1945⟩,⟨(R Z2857 u103 103),Z6985,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z427 65),Z4309,(R Z7783 u110 110),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6453,Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7122,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4539 u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u91 Z1422 91),(R (R Z5708 u103 103) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u15 Z2417 15),Z6724,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3341,Z7250,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,Z7450,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z5164,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z6907,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R Z7663 u110 110),(R u78 Z263 78)⟩,⟨Z1146,Z5407,Z1146,Z1146⟩,⟨Z1982,Z6254,Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z7010,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z7823 u110 110),(R u91 Z529 91)⟩,⟨Z1299,(R (R Z5622 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2236,Z6522,Z2236,Z2236⟩,⟨(R u128 Z3091 128),Z7147,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4588 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1474,(R Z5745 u103 103),Z1474,Z1474⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6756,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3718,(R Z7483 u110 110),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z6062,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z6928 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,(R (R Z3922 u32 32) u96 96),Z7702,Z334⟩,⟨Z1174,(R Z5522 u106 106),Z1174,Z1174⟩,⟨(R u112 Z2067 112),Z6316,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2936 121),Z7042,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4452 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,(R (R Z5645 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u112 Z2285 112),Z6577,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3183,Z7185,Z3183,Z3183⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5779 u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2585,Z6815,Z2585,Z2585⟩,⟨Z3495,Z7317,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3745,Z7549,(R u68 Z165 68)⟩,⟨Z1088,Z5309,Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6118,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,(R Z6955 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z4198,Z7749,(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),Z5584,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z7077,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4470 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1381 91),(R Z5671 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2345 u110 110),Z6654,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 Z3247 128),Z7216,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z894,(R (R Z5060 u32 32) u96 96),Z894,Z894⟩,⟨(R u15 Z1573 15),Z5810,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2665,(R Z6852 u110 110),Z2665,Z2665⟩,⟨Z3548,(R Z7388 u110 110),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7431,(R u65 Z24 65)⟩,⟨(R u91 Z952 91),(R (R Z5126 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1739,Z5954,Z1739,Z1739⟩,⟨(R u53 Z2724 53),Z6892,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3826,(R Z7627 u110 110),(R u65 Z213 65)⟩,⟨Z1124,(R Z5368 u103 103),Z1124,Z1124⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u52 Z2878 52),Z6989,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z436,(R (R Z4371 u32 32) u96 96),(R Z7791 u110 110),Z436⟩,⟨(R u121 Z1268 121),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6470,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z7129,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4550 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u91 Z1430 91),(R Z5721 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u15 Z2421 15),Z6728,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,Z7254,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,Z7458,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5189,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1791,(R Z6014 u110 110),Z1791,Z1791⟩,⟨(R u117 Z2744 117),Z6911,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z3875,Z7675,Z270⟩,⟨Z1156,(R (R Z5509 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1995,Z6266,Z1995,Z1995⟩,⟨(R u57 Z2921 57),Z7017,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4432 u32 32) u96 96) u106 106),Z7834,(R u4 Z548 4)⟩,⟨Z1308,(R (R Z5627 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2240,Z6538,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7159 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4604,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1481,(R Z5750 u103 103),Z1481,Z1481⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6781,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3422,(R Z7283 u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3725,Z7506,(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),(R Z5247 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6074,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2761 53),Z6935,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4128,Z7715,(R u4 Z341 4)⟩,⟨Z1178,(R Z5534 u103 103),Z1178,Z1178⟩,⟨(R u112 Z2073 112),Z6329,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2941 121),Z7048,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4456 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R (R Z5649 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2299,Z6590,Z2299,Z2299⟩,⟨(R Z3209 u110 110),Z7191,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4682,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1534 78),(R Z5785 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2609 u116 116),(R Z6825 u110 110),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3505,Z7344,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R Z7561 u110 110),(R u68 Z169 68)⟩,⟨Z1100,(R (R Z5340 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z6130,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),Z6964,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4216 u106 106),Z7756,(R u68 Z379 68)⟩,⟨Z1212,(R (R Z5590 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2147,(R Z6386 u110 110),Z2147,Z2147⟩,⟨(R u121 Z2974 121),Z7087,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4490,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1388 91),Z5681,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2354,(R Z6676 u110 110),Z2354,Z2354⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7227,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨Z901,(R Z5077 u103 103),Z901,Z901⟩,⟨(R u91 Z1597 91),Z5828,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2670 52),Z6860,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3570,Z7399,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33024 ok33024)
