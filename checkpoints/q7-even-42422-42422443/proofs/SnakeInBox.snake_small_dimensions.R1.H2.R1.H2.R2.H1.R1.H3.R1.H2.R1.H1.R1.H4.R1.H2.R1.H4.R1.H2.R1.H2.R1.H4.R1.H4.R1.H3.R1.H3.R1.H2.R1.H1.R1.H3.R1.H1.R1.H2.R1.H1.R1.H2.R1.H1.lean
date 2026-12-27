import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 11677925422) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022405085873045518) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 1153022670817132582) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 98963563118599) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 917558) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308434414017740820) (lf 140752723410980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523800679)) (node (node (lf 1237015) (lf 1135019265344110668) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 126457662455886) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698504347) (lf 8559955859918876213260) (lf 14698504347) (lf 14698504347)) (lf 3211529)) (node (node (lf 122608365609119) (lf 113260301680718) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796044446) (lf 8486457150283939741774) (lf 139650796044446) (lf 139650796044446)) (node (lf 8781695141208057757862) (lf 1153049057888632852) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 98962757828660) (lf 3959808043) (lf 3959808043)) (node (lf 15906480269) (lf 1130511268542185492) (lf 15906480269) (lf 15906480269)) (node (lf 7584161841) (lf 8191327243009885143088) (lf 7584161841) (lf 7584161841))) (node (node (lf 13758734477) (lf 8053506055) (lf 13758734477) (lf 13758734477)) (node (lf 1369121227842879528) (lf 117655261069366) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 140749300523056) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 10805780629) (lf 116557158842452) (lf 10805780629) (lf 10805780629)) (node (lf 12416614568) (lf 14362214486) (lf 12416614568) (lf 12416614568)) (node (lf 8523604047) (lf 1153043559793541132) (lf 8523604047) (lf 8523604047)) (lf 3178773)) (node (node (lf 1318945) (lf 10604118116) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1135020364117508174) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205487591464) (lf 1153040261929697302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342663))) (node (node (node (lf 1105927) (lf 1294343) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770998018190) (lf 1044959918186889238) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007251) (lf 1153043563014766652) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581174406) (lf 14227767301) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 12483231802) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1044959920737026108) (lf 135804653068439) (lf 135804653068439)) (lf 9445872513900345131196)) (node (node (lf 12550627475) (lf 126452897808486) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 15436021862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 1153029266276384782) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178785)) (node (node (lf 88255274378863047984037892) (lf 7600896322462261133356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1144031961552912470) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 6789149504627947126816) (lf 811051) (lf 811051)) (lf 3440987))) (node (node (node (lf 1646727) (lf 954858787574546478) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 981883682867068980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 1022421579755667488) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 10403094675) (lf 983047) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 1144016568390123578) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441764553) (lf 1022439175700070488) (lf 119311441764553) (lf 119311441764553)) (lf 9445881521099734106302)) (node (node (lf 12684894349) (lf 102265185501242) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 963882478497087564) (lf 12685058221) (lf 12685058221)) (node (lf 107598678058756990325784612) (lf 8560036929110215540756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457327)) (node (node (lf 88858040197222780681601030) (lf 1035922479812231212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 729161) (lf 124807724097604) (lf 729161) (lf 729161)) (node (lf 1663147) (lf 1153040262600785952) (lf 1663147) (lf 1663147)) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 7822338317239982850094) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 1022425976594284558) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 1153030367398641702) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 442373) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 963882476215304246) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916741) (lf 1022424878693253158) (lf 14295916741) (lf 14295916741)) (lf 7986798647)) (node (node (lf 1252047979033059334) (lf 963883579015348302) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 34638307680279) (lf 139651802185806) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794253) (lf 1153003977374351372) (lf 1794253) (lf 1794253)) (lf 3326217)) (node (node (lf 105014032031887) (lf 963886879093735508) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 963883577471844430) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 6789140491931134230550) (lf 62129454243941) (lf 62129454243941)) (lf 3277117))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 8043618184630142189620) (lf 11745452195) (lf 11745452195)) (node (lf 5302181903) (lf 1044959918052671508) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 8560136028093227171896) (lf 958547) (lf 958547))) (node (node (lf 1216014781350232070) (lf 918836587625283642) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 97318524526761) (lf 8053981238) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 882806688678707256) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 14630551642) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 8559964868217642598414) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 88521290481808) (lf 10604183664) (lf 88521290481808) (lf 88521290481808)) (node (lf 7822338331541218279556) (lf 116556286427220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541313192) (lf 1153011674895384602) (lf 128108541313192) (lf 128108541313192)) (lf 3244369))) (node (node (node (lf 581639) (lf 113260301967438) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 918833286741590068) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583948877) (lf 1022420479841370138) (lf 7583948877) (lf 7583948877)) (node (lf 2023635) (lf 1153043563148984382) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 14362001415) (lf 10805715085) (lf 10805715085)) (node (lf 837768498751226002) (lf 918836586081779770) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 1022439173955239998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529086)) (node (node (lf 120409073901723) (lf 138547525812336) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 16912449648) (lf 68723570860085) (lf 68723570860085)) (node (lf 778273) (lf 1153049057485979662) (lf 778273) (lf 778273)) (lf 3195173)) (node (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 1135026961187274842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 7969786161343779700768) (lf 1941731) (lf 1941731)) (lf 3375457))) (node (node (node (lf 1646725) (lf 1035923580867362862) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 1035926877858742324) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698602707) (lf 1022439171941974048) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 12013756563) (lf 16912539772) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 117661435084876) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647448) (lf 140754334449752) (lf 119311374647448) (lf 119311374647448)) (lf 17249059068)) (node (node (lf 1548437) (lf 14362591318) (lf 1548437) (lf 1548437)) (node (lf 1135011022429913260) (lf 981896877006602316) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 1153022669609173012) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)) (node (node (lf 783718705347707014) (lf 11677384750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 8560081973902582349860) (lf 8389533805) (lf 8389533805)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 1022405086275698708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 7231952435987167510576) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 112159112134710) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 981897974504865846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449557) (lf 1044959919260631078) (lf 16443449557) (lf 16443449557)) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 113258624057422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 126458065109076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072781) (lf 1153018271025725452) (lf 2072781) (lf 2072781)) (lf 3260685)) (node (node (lf 122606218043535) (lf 981902377114878038) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 9371927887421373104206) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1153018271696814102) (lf 66527500754985) (lf 66527500754985)) (lf 3195205))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 116560312827956) (lf 12550758539) (lf 12550758539)) (node (lf 122609439694991) (lf 1022401787874983958) (lf 122609439694991) (lf 122609439694991)) (node (lf 974931) (lf 8191327247407931654200) (lf 974931) (lf 974931))) (node (node (lf 113811198713999) (lf 102263507779642) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457409680) (lf 112162668904506) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 1044959920468590648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2072701)) (node (node (lf 50031738707987) (lf 117655797940231) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 138553095848026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612367) (lf 1153011674090078222) (lf 140202699612367) (lf 140202699612367)) (lf 3227927)) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965060) (lf 116556286525524) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 893027) (lf 1153022670011826202) (lf 893027) (lf 893027)) (lf 3424597))) (node (node (node (lf 1630343) (lf 11543814188) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9298077846437966217268) (lf 103915728511117) (lf 103915728511117)) (node (lf 925769) (lf 1022435873004388378) (lf 925769) (lf 925769)) (node (lf 2056371) (lf 1153049061109858372) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 927843785336537146) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022435875822960708) (lf 1777753) (lf 1777753)) (lf 141304358953183)) (node (node (lf 1319067) (lf 11544018988) (lf 1319067) (lf 1319067)) (node (lf 1423205656064114740) (lf 139654889193596) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 843875) (lf 8559982885914686996500) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 810742502000967812) (lf 11543707692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 139646433362020) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8191183119025716002848) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 1384601) (lf 98964972421172) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 102261292744758) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022408385884373028) (lf 14698569875) (lf 14698569875)) (lf 16980549845)) (node (node (lf 1243022085866012676) (lf 17046757502) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 6936804533563976614036) (lf 13691125836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 140754334498910) (lf 1794139) (lf 1794139)) (lf 2105596)) (node (node (lf 88521357615247) (lf 1294448) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 112158239916108) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 1153025968144105492) (lf 131407277777095) (lf 131407277777095)) (lf 3522871)) (node (node (lf 1035923583015338118) (lf 112161863598126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1022424876948422668) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1153024869706203172) (lf 7315693613) (lf 7315693613)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 981880384332185646) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 1022418280415428628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 1153024870511509552) (lf 17114718415) (lf 17114718415))) (node (node (lf 1207006484530044932) (lf 117656670355510) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1450033) (lf 963886874261880886) (lf 1450033) (lf 1450033)) (node (lf 134704738771093) (lf 1022424879364341808) (lf 134704738771093) (lf 134704738771093)) (lf 13872496543863466164280)) (node (node (lf 10268893333) (lf 1135020364721520718) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445291048) (lf 139652204838996) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6376087631) (lf 1153024868095590412) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 1144031963700510806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8338874188302428700867) (lf 9298194954321929224270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 1153024868766679062) (lf 66527500738601) (lf 66527500738601)) (lf 3162439))) (node (node (node (lf 1155205) (lf 8926461959) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 126455917625396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 1022424877619511318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 679987) (lf 1153025970828460092) (lf 679987) (lf 679987))) (node (node (lf 113811198828687) (lf 13690830855) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022424880169648188) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065690684)) (node (node (lf 10671579283) (lf 119855693889626) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 983140) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976598687) (lf 8560117990604973473806) (lf 122609976598687) (lf 122609976598687)) (lf 3162395)) (node (node (lf 1351717) (lf 8486313016404165951532) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9298140915524447191126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007727) (lf 1153030366593335322) (lf 1007727) (lf 1007727)) (lf 3424599))) (node (node (node (lf 1188989886728814596) (lf 11678031918) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 130304812884133) (lf 954862084565925940) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 1022408385615937568) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1153049062452035672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 15436144742) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 981886980865081402) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 1022435875957178438) (lf 8120901719) (lf 8120901719)) (lf 141304358756543)) (node (node (lf 1548443) (lf 1294390) (lf 1548443) (lf 1548443)) (node (lf 139100906021045) (lf 927853681478058060) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1153009475469443092) (lf 1859747) (lf 1859747)) (lf 3522861)) (node (node (lf 56628003282983) (lf 918828889500385324) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 138546787582064) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1153025968949411872) (lf 1859787) (lf 1859787)) (lf 3506533))) (node (node (node (lf 1138699) (lf 918833288956182580) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 14362001462) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972369429) (lf 1022424878559035428) (lf 48933972369429) (lf 48933972369429)) (lf 8523817079)) (node (node (lf 12147925139) (lf 112159112495180) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 116562057658446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844702937114) (lf 5682263784414951669772) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3416479)) (node (node (lf 105014166282391) (lf 927853684028194892) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 9298194953222417596492) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 8560262109091584475156) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 3825541159) (lf 119858445107246) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1044959917515800588) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 6789194543922755797030) (lf 16980484269) (lf 16980484269)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 138550143057966) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 1022420479036063758) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 1153024869840420902) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 98964099989511) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 983094) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486509076) (lf 1022413883576811558) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8523800663)) (node (node (lf 1252030384766599174) (lf 1144026464598868044) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 34638441930791) (lf 13825343566) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1153002877862707212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 87421577519247) (lf 1035941174596911182) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019321196232862) (lf 954876378753957966) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076843046387410583718) (lf 7305604289999667413014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 98963563135028) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 1153040263674527792) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046280383705464964) (lf 138547391594550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126824) (lf 1135024762163740726) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106587207) (lf 140754334122032) (lf 48934106587207) (lf 48934106587207)) (lf 1040507)) (node (node (lf 12416393365) (lf 116554944118791) (lf 12416393365) (lf 12416393365)) (node (lf 12416614552) (lf 14362280022) (lf 12416614552) (lf 12416614552)) (node (lf 52232909938767) (lf 1153049057351761932) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 2359329) (lf 10604183652) (lf 2359329) (lf 2359329)) (node (lf 97926090784102505085681668) (lf 963886876006727764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249672) (lf 1153043560464629782) (lf 15638249672) (lf 15638249672)) (lf 3457357))) (node (node (node (lf 122887) (lf 1294471) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 7600977391653600460852) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 140752723296278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007219) (lf 1153049060572987452) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 14228168788) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 138550948364346) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 140752723607612) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 12550627467) (lf 126452763656294) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 138553901154406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530088606) (lf 1153030365788028942) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211553)) (node (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1135024762164019286) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 7305658338692754096160) (lf 614443) (lf 614443)) (lf 3473755))) (node (node (node (lf 1187973) (lf 963865986829303854) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1035926877187637300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1022424878290599968) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 10403111059) (lf 1106040) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1135009369001230394) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764505) (lf 1044959922616074328) (lf 119311441764505) (lf 119311441764505)) (lf 9445881521099733975230)) (node (node (lf 1319053) (lf 13691502668) (lf 1319053) (lf 1319053)) (node (lf 139100905971885) (lf 9298122895628379537484) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 1153012774004375572) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211569)) (node (node (lf 88859811084653856798556166) (lf 1035922480349102124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860233) (lf 1022398488668962828) (lf 860233) (lf 860233)) (node (lf 9224444023323630321834) (lf 1153043561135718432) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539303)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 7822347324439237607470) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1022439170734014478) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 1153040263003439142) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 1089590) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 112158239719478) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1022425978204897318) (lf 14295916693) (lf 14295916693)) (lf 7986667575)) (node (node (lf 118208171548823) (lf 981897977390645326) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 2072795) (lf 1153006176397639692) (lf 2072795) (lf 2072795)) (lf 3178765)) (node (node (lf 122606218076303) (lf 116558836662356) (lf 122606218076303) (lf 122606218076303)) (node (lf 5570601027) (lf 963883578008715342) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 7305658333195195957270) (lf 66527500755045) (lf 66527500755045)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 837768494254080052) (lf 12550791339) (lf 12550791339)) (node (lf 6375989263) (lf 1130531059751780372) (lf 6375989263) (lf 6375989263)) (node (lf 958515) (lf 1153024871048380472) (lf 958515) (lf 958515))) (node (node (lf 1216014783430647814) (lf 927843783054671879) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524526737) (lf 138546787516470) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641372183) (lf 1022424879901212728) (lf 52232641372183) (lf 52232641372183)) (lf 2089211)) (node (node (lf 14564139161) (lf 117656670568534) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 1153003977508569102) (lf 122610245099727) (lf 122610245099727)) (lf 3326229)) (node (node (lf 1335331) (lf 139648580960368) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1035944470044786772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108541313192) (lf 8560036932408750424090) (lf 128108541313192) (lf 128108541313192)) (lf 3260753))) (node (node (node (lf 1171591) (lf 126454441500774) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 8486421107193269551156) (lf 103915728511141) (lf 103915728511141)) (node (lf 925775) (lf 1130506870898262042) (lf 925775) (lf 925775)) (node (lf 2023603) (lf 1153049060707205182) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 9298077849736501100602) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1044959920871243838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014)) (node (node (lf 8043618172539877081226) (lf 139647037456496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 17046683760) (lf 68723570860077) (lf 68723570860077)) (node (lf 729121) (lf 7305586274501646270484) (lf 729121) (lf 729121)) (lf 3227941)) (node (node (lf 6641602578041397330052) (lf 119858310889516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 9372081016405773746266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 8191147090228696973344) (lf 2056429) (lf 2056429)) (lf 3408225))) (node (node (node (lf 1253521) (lf 95666572230702) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 1035926878395613236) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (lf 7852564565)) (node (node (lf 14161240211) (lf 17046683653) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 119860458373196) (lf 103916265447573) (lf 103916265447573)) (node (lf 977398781112287384) (lf 1044959923018727518) (lf 977398781112287384) (lf 977398781112287384)) (lf 17249059068)) (node (node (lf 1548429) (lf 14631026778) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 9298140910026889052236) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 8560136008302017871892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 954858784151748654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 1022418279878557708) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1153018272636338212) (lf 7584194605) (lf 7584194605)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 7896161322331974303790) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022407285298987028) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 8560118009296671146032) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206988890263601156) (lf 112159246352438) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715651726) (lf 113256409186358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368533) (lf 140752723427366) (lf 14564368533) (lf 14564368533)) (lf 139654554501334)) (node (node (lf 963853893275631750) (lf 113258758275150) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 14227996756) (lf 1515577) (lf 1515577)) (node (lf 138553096569036) (lf 7231952416195958210572) (lf 138553096569036) (lf 138553096569036)) (lf 3293453)) (node (node (lf 122608365592727) (lf 117658348191830) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 1035941170838798414) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 8560117995003019984918) (lf 66528037642341) (lf 66528037642341)) (lf 3227973))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 131406606491847) (lf 1022405086409916438) (lf 131406606491847) (lf 131406606491847)) (node (lf 974899) (lf 1153040264211398712) (lf 974899) (lf 974899))) (node (node (lf 96217938911371) (lf 102263507845178) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318457376912) (lf 113262180548666) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881991) (lf 1130531062167699512) (lf 122610110881991) (lf 122610110881991)) (lf 1711436586065756268)) (node (node (lf 50031738707979) (lf 119855693725786) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559987) (lf 139652607492186) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245034143) (lf 8560036925811680657422) (lf 122610245034143) (lf 122610245034143)) (lf 3277079)) (node (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1144030862041284692) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1153024869035114522) (lf 893003) (lf 893003)) (lf 3490133))) (node (node (node (lf 335879) (lf 94566926385196) (lf 335879) (lf 335879)) (node (lf 130304812916909) (lf 927840486801653812) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271052682756168) (lf 1044959918455324698) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1859795) (lf 1153043563685855302) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1089636) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 963872581550260282) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401685) (lf 1044959921273897028) (lf 5973401685) (lf 5973401685)) (lf 141304358953151)) (node (node (lf 12684845205) (lf 11678236718) (lf 12684845205) (lf 12684845205)) (node (lf 1423205656064065580) (lf 8043708269816829296716) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 811075) (lf 1153006176934510612) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1144052852273938532) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 8560118000500578123808) (lf 2056431) (lf 2056431)) (lf 3391845))) (node (node (node (lf 1646745) (lf 12080685108) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 13690830902) (lf 34637770711055) (lf 34637770711055)) (node (lf 8043744303020015894674) (lf 1022413883442593828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549813)) (node (node (lf 1243039678052057092) (lf 112159112331340) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9002857885867424759972) (lf 13691191372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 140753059471464) (lf 52232909905947) (lf 52232909905947)) (lf 3195139)) (node (node (lf 105014166282395) (lf 1294456) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 1144026463994675276) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 7969876226739257507860) (lf 131407277777063) (lf 131407277777063)) (lf 3178809)) (node (node (lf 1384489) (lf 113261375242286) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022425976460066828) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1153029267752779812) (lf 8389501005) (lf 8389501005)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 9298140893534214635566) (lf 15637881001) (lf 15637881001)) (node (lf 13758980293) (lf 1022420479438716948) (lf 13758980293) (lf 13758980293)) (node (lf 17114718383) (lf 1153025970023153712) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988683) (lf 8926298166) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 116556286296118) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295802005) (lf 1044959919931719728) (lf 14295802005) (lf 14295802005)) (lf 13872496543863466033208)) (node (node (lf 10805780631) (lf 1135020364855738446) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262908968) (lf 119861129461846) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8523604059) (lf 1153029266142167052) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 119857371545690) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 113257751642190) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1153025968278323222) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 1220741) (lf 95668115922990) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 12080513076) (lf 33538393350157) (lf 33538393350157)) (node (lf 999912930287337614) (lf 1022425977131155478) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111830139851395718072385586) (lf 1153029269363392572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 13691314252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959857203) (lf 12483067962) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1130511271226540092) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 10671579275) (lf 8926396516) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 16912449636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579551) (lf 1153022669206519822) (lf 140202699579551) (lf 140202699579551)) (lf 3195163)) (node (node (lf 29140078370853) (lf 810742498980167724) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9371927891819419615318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 1153043560733065242) (lf 909387) (lf 909387)) (lf 3490135))) (node (node (node (lf 1187975) (lf 918829990421299246) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 954862085102796852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1153049062854688862) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 1089648) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 981886981401952314) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385289) (lf 1022439174492110918) (lf 5973385289) (lf 5973385289)) (lf 140204310257855)) (node (node (lf 10805747853) (lf 112160789856310) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 9298086866831360507980) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 6789140490831622602772) (lf 57731139018789) (lf 57731139018789)) (lf 3359023)) (node (node (lf 30239724199971) (lf 918828890037256236) (lf 30239724199971) (lf 30239724199971)) (node (lf 598085) (lf 139646433427568) (lf 598085) (lf 598085)) (node (lf 1859755) (lf 1153029267484344352) (lf 1859755) (lf 1859755)) (lf 3359079))) (node (node (node (lf 1006739467) (lf 918833289090400308) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 14630469686) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1022435873675477028) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 117110136283283) (lf 112159246712908) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 117661569302606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388194831515674) (lf 6051198665889813790732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 122606352326807) (lf 1035940075085283404) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551768223) (lf 112158240014412) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805189808295) (lf 1153040261795479572) (lf 135805189808295) (lf 135805189808295)) (lf 3326265)) (node (node (lf 7046766631) (lf 11677761582) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 140752723214348) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 8560081975002093977638) (lf 15906480301) (lf 15906480301)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 139649654702126) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022421578547707918) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 8560145025396877279270) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 1135006071070359604) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 16912449590) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564368595) (lf 1022418281623388198) (lf 14564368595) (lf 14564368595)) (lf 8523800631)) (node (node (lf 1252047976952643590) (lf 954876376337989637) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34638441930775) (lf 13825409102) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794261) (lf 7305586270103599759372) (lf 1794261) (lf 1794261)) (lf 3260681)) (node (node (lf 105014032031895) (lf 113260301779022) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650795946142) (lf 9298113889528636407886) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870067985174806694) (lf 1153006177068728342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 102266661453876) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1022435872601735188) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 1153043562209460272) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 12483338298) (lf 1171471) (lf 1171471)) (node (lf 1369155862660497448) (lf 1135026961187029046) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 52232775721031) (lf 1022420481854636088) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 14563877013) (lf 116557293158484) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 138552827412566) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451415) (lf 8559955861018387841038) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 10805829785) (lf 126454441312358) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 9298122900026426048596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638249640) (lf 1153049058022850582) (lf 15638249640) (lf 15638249640)) (lf 3490125))) (node (node (node (lf 188423) (lf 112160790323276) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 7822338320538517733428) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231113) (lf 140754333909014) (lf 5302231113) (lf 5302231113)) (node (lf 2056439) (lf 1153030369009254462) (lf 2056439) (lf 2056439))) (node (node (lf 10805715087) (lf 14228185172) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 139650460008506) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 140754334220348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975227999)) (node (node (lf 14698373275) (lf 126451891093511) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (node (lf 778329) (lf 1153040261392826382) (lf 778329) (lf 778329)) (lf 3244321)) (node (node (lf 99517145063587) (lf 113261241024556) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023109831) (lf 1135026961187209306) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 8560036935707285307424) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139))) (node (node (node (lf 1253509) (lf 981880385338818606) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 98963563511860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1022425977802244128) (lf 14295916739) (lf 14295916739)) (lf 8389566565)) (node (node (lf 12013723795) (lf 16912449541) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 113263388508236) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374647496) (lf 140751984681048) (lf 119311374647496) (lf 119311374647496)) (lf 9445881521099197104318)) (node (node (lf 1548449) (lf 13825720398) (lf 1548449) (lf 1548449)) (node (lf 16980091061) (lf 981896875664425036) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1153018271562596372) (lf 1892455) (lf 1892455)) (lf 3260721)) (node (node (lf 88859811120685952419553286) (lf 98967723868206) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 1022405085738827788) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1153049058693939232) (lf 1941613) (lf 1941613)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 8486430111093989425198) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 140752723230734) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 1153043561538371622) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 442375) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 954876376337989686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 1022435873809694758) (lf 117112149942421) (lf 117112149942421)) (lf 17114783975)) (node (node (lf 118208171532435) (lf 113258623959118) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 119860995244116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745101) (lf 1153009474932572172) (lf 1745101) (lf 1745101)) (lf 3195149)) (node (node (lf 122608365592731) (lf 116558836727892) (lf 122608365592731) (lf 122608365592731)) (node (lf 5033746499) (lf 9371909873022863589454) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 8560036930209727168534) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 140752723279892) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007735) (lf 8560145035292481929272) (lf 1007735) (lf 1007735))) (node (node (lf 9961593105863866925062) (lf 963872583764852794) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 797232803100295312) (lf 139646433361974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151174) (lf 1022425979412856888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 7969822190145161576596) (lf 117656804786262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 14630649946) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 1153006176531857422) (lf 140202699612375) (lf 140202699612375)) (lf 3162391)) (node (node (lf 2617548835) (lf 138549069316216) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 1035944470581657684) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638003880) (lf 1153018271965249562) (lf 15638003880) (lf 15638003880)) (lf 3342673))) (node (node (node (lf 1237127) (lf 10604290160) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 918833287546896436) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583932489) (lf 1022424877887946778) (lf 7583932489) (lf 7583932489)) (node (lf 2056419) (lf 8560181070686570725444) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 14630821978) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 8043708259921224646714) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 140754334236734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544365527102)) (node (node (lf 10805797013) (lf 138547391594616) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 16912449656) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520355442720) (lf 8559964871516177481748) (lf 193520355442720) (lf 193520355442720)) (lf 3260709)) (node (node (lf 774711505958748292) (lf 11543543852) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489772093574) (lf 126451891093604) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1153018272367902752) (lf 1941707) (lf 1941707)) (lf 3490145))) (node (node (node (lf 1384593) (lf 95666438078510) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 98964100481076) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 140752723378208) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 17046741118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 13691027532) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 140752387334238) (lf 119311374549144) (lf 119311374549144)) (lf 17249059068)) (node (node (lf 846764701211852940) (lf 1294436) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 1035940071327170636) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 1153024868632461332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 1035920284480454790) (lf 95665028251694) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1022420478901846028) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7231952429390097743908) (lf 8389501029) (lf 8389501029)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 963865985285799982) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 1022408384810631188) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 1153022671488221232) (lf 16040911055) (lf 16040911055))) (node (node (lf 1207006482449645572) (lf 116553870131205) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8781505959783715618958) (lf 1035941170838618166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704738771141) (lf 1022418282294476848) (lf 134704738771141) (lf 134704738771141)) (lf 66527500640313)) (node (node (lf 963857191877664902) (lf 113258624122958) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 66524279136309) (lf 14228062292) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 8560117989505461846028) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 122608365592719) (lf 117658348290134) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 113257214672974) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 1153022669743390742) (lf 62129454227497) (lf 62129454227497)) (lf 3260741))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 119858847760436) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 1022408384944848918) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 1153043562746331192) (lf 811091) (lf 811091))) (node (node (lf 113810124955787) (lf 102262634921991) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 116560715481146) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804653084887) (lf 140749837197368) (lf 135804653084887) (lf 135804653084887)) (lf 14020088513050675347516)) (node (node (lf 1270046982567772170) (lf 119855693824090) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105016045559963) (lf 15435874404) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 1153012773601722382) (lf 140202699612319) (lf 140202699612319)) (lf 3293463)) (node (node (lf 12013854883) (lf 7600869300864496861228) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 981902374027870294) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 8560145018799807512602) (lf 892971) (lf 892971)) (lf 3359063))) (node (node (node (lf 335877) (lf 94565516541959) (lf 335877) (lf 335877)) (node (lf 130304007577741) (lf 9298086853637220974644) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 140754333941786) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1153049061244076102) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1106020) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 963872582355566650) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 140752723673156) (lf 66526426882133) (lf 66526426882133)) (lf 141304358887647)) (node (node (lf 1269909) (lf 918829992099020846) (lf 1269909) (lf 1269909)) (node (lf 103916399665325) (lf 927853680135880780) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 8191075026037589147668) (lf 1892579) (lf 1892579)) (lf 3309863)) (node (node (lf 56627600613411) (lf 139649520484396) (lf 56627600613411) (lf 56627600613411)) (node (lf 598087) (lf 1135033558256975974) (lf 598087) (lf 598087)) (node (lf 1958091) (lf 1153022670414479392) (lf 1958091) (lf 1958091)) (lf 3424613))) (node (node (node (lf 1646761) (lf 12080021511) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 13825065014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 1022418281489170468) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 10182981059645083369476) (lf 112159112429644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 138552156323916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844703002698) (lf 140754334580840) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227907)) (node (node (lf 122606352326811) (lf 16912728188) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911243935) (lf 1035940071998275660) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805324288167) (lf 1153029266679037972) (lf 135805324288167) (lf 135805324288167)) (lf 3227961)) (node (node (lf 2751782949) (lf 116559910174766) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 1153043561404153892) (lf 8389500973) (lf 8389500973)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 12080037940) (lf 3154485291) (lf 3154485291)) (node (lf 15906480325) (lf 1130506870495608852) (lf 15906480325) (lf 15906480325)) (node (lf 16040714415) (lf 1153029268558086192) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758472331) (lf 8926396470) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688745) (lf 981902372551442486) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 140749300326448) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543862660726840)) (node (node (lf 12416393367) (lf 981901273039798277) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262892584) (lf 14362116182) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6376054863) (lf 1153030365653811212) (lf 6376054863) (lf 6376054863)) (lf 3260687)) (node (node (lf 8191210140627843104910) (lf 1144034162723766362) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042021443) (lf 1135020364117442638) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642281) (lf 1153029266813255702) (lf 66528037642281) (lf 66528037642281)) (lf 3227975))) (node (node (node (lf 1351813) (lf 1294341) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 12080578612) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071970524325265550) (lf 1022435872735952918) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 1153030368875036732) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 13825515598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1022435875286089788) (lf 118211661586583) (lf 118211661586583)) (lf 17249050869)) (node (node (lf 12550660251) (lf 8926462052) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 17046683748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 1153024868229808142) (lf 140202699514015) (lf 140202699514015)) (lf 3244315)) (node (node (lf 55528894341157) (lf 11543167020) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 117655798153302) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 1153049058291286042) (lf 909355) (lf 909355)) (lf 3359067))) (node (node (node (lf 1253511) (lf 918829990555516974) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 8043744285419708792884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1022418281220735008) (lf 6107586627) (lf 6107586627)) (lf 8389599349)) (node (node (lf 3422740499) (lf 1106032) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 9298140900131284402234) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901717) (lf 1044959921408114758) (lf 8120901717) (lf 8120901717)) (lf 140203773386943)) (node (node (lf 12684894357) (lf 138549069316150) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021037) (lf 9371873843126332932172) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 7231862348601457147924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408175)) (node (node (lf 56628540137507) (lf 9298086849239174463532) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286981) (lf 1144052852273938544) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1153030366995988512) (lf 2056395) (lf 2056395)) (lf 3408231))) (node (node (node (lf 1812045835) (lf 98964972798004) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 819254) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623812) (lf 1022439172210409508) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147479)) (node (node (lf 14295670933) (lf 1135019264605519877) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930803) (lf 119860592590926) (lf 34638441930803) (lf 34638441930803)) (node (lf 14967070923) (lf 7231790286609372577804) (lf 14967070923) (lf 14967070923)) (lf 3383707)) (node (node (lf 105014166282383) (lf 112160790216780) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 1144026463994773580) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870068535266394310) (lf 8560289130689348747284) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 3288670245) (lf 126455514972206) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 140754333827084) (lf 6107521035) (lf 6107521035)) (node (lf 138554371571884) (lf 1153018272770555942) (lf 138554371571884) (lf 138554371571884)) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 7600977388355065577518) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1022424877082640398) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1153025969352065062) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 102263507337270) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 17046683702) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530437) (lf 1022420480646676518) (lf 119311307530437) (lf 119311307530437)) (lf 7986798679)) (node (node (lf 10256777044238822162438) (lf 963883578881130574) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 138552290541646) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980336845) (lf 8559964867118130970636) (lf 16980336845) (lf 16980336845)) (lf 3293449)) (node (node (lf 122606218076311) (lf 1135020366399242318) (lf 122606218076311) (lf 122606218076311)) (node (lf 1597507) (lf 8043744299713359953998) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1153009475603660822) (lf 1908841) (lf 1908841)) (lf 3244349))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 7600896326860307644468) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 1022439171136667668) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 1153049059767681072) (lf 958563) (lf 958563))) (node (node (lf 1215997189164187654) (lf 918836587491065914) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369155862660481064) (lf 7517012022) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 52232775720983) (lf 855785090914435128) (lf 52232775720983) (lf 52232775720983)) (lf 1007675)) (node (node (lf 12416458905) (lf 116556286296071) (lf 12416458905) (lf 12416458905)) (node (lf 12416516248) (lf 139652339056726) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451407) (lf 1153002877996924942) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 10805829777) (lf 126454441377894) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115943860034904068) (lf 981901274516242516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541313192) (lf 1153009475872096282) (lf 128108541313192) (lf 128108541313192)) (lf 3211601))) (node (node (node (lf 319495) (lf 113260301951054) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 7896125296833490157620) (lf 97318390292621) (lf 97318390292621)) (node (lf 647245) (lf 1022405086678351898) (lf 647245) (lf 647245)) (node (lf 2023651) (lf 1153040264614051902) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 14362386518) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 7600977394952135344186) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1022424880303865918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902529118)) (node (node (lf 102815008776339) (lf 138547391594608) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 983152) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376071201) (lf 1153043559927758862) (lf 6376071201) (lf 6376071201)) (lf 3277089)) (node (node (lf 99517413499043) (lf 116559775957036) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 1144034160576168026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1153012774809681952) (lf 1958125) (lf 1958125)) (lf 3318163))) (node (node (node (lf 1384581) (lf 95666572132398) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 98964100382772) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1022435873407041568) (lf 14295916691) (lf 14295916691)) (lf 8389566549)) (node (node (lf 14161207443) (lf 16912523388) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 116561923440716) (lf 99517816152213) (lf 99517816152213)) (node (lf 977398781112287384) (lf 140752723837016) (lf 977398781112287384) (lf 977398781112287384)) (lf 9408965512754617893054)) (node (node (lf 1220749) (lf 14228373588) (lf 1220749) (lf 1220749)) (node (lf 16980091053) (lf 981896876469731404) (lf 16980091053) (lf 16980091053)) (node (lf 65427989127239) (lf 8560117993903508357140) (lf 65427989127239) (lf 65427989127239)) (lf 3309873)) (node (node (lf 127005338427555) (lf 810743597954924590) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 1022407284762116108) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 6789194542823244169252) (lf 7584194661) (lf 7584194661)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 927837188266770478) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 140754333843470) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 1153049059096592422) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 1105974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 963883575726948406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368581) (lf 1022439172344627238) (lf 14564368581) (lf 14564368581)) (lf 17114783959)) (node (node (lf 711652314142883974) (lf 1035941173053407310) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 14227898452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072789) (lf 1153011673955860492) (lf 2072789) (lf 2072789)) (lf 3244301)) (node (node (lf 105014031999119) (lf 1135023664934125652) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 9298140911126400680014) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 1153012774138593302) (lf 62129454243881) (lf 62129454243881)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 113261777895476) (lf 12550758563) (lf 12550758563)) (node (lf 122609439695047) (lf 140754333892628) (lf 122609439695047) (lf 122609439695047)) (node (lf 974947) (lf 1153025970560024632) (lf 974947) (lf 974947))) (node (node (lf 113810124972175) (lf 102263507681338) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318457409704) (lf 138546787582006) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038939215151126) (lf 1022435875017654328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 1269787) (lf 117656670634070) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 14630715482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099679) (lf 1153009475066789902) (lf 122610245099679) (lf 122610245099679)) (lf 3211543)) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 9298194957620464107604) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909421) (lf 8560117997202043240474) (lf 909421) (lf 909421)) (lf 3375445))) (node (node (node (lf 1368199) (lf 10604306544) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 918833288083767348) (lf 130304007577765) (lf 130304007577765)) (node (lf 925773) (lf 1022425977399590938) (lf 925773) (lf 925773)) (node (lf 2056403) (lf 1153043563551637572) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378060) (lf 14630469639) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 33538661834773) (lf 927843784531230778) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 1022425980218163268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457101795695841518534718)) (node (node (lf 12684894363) (lf 139646433427463) (lf 12684894363) (lf 12684894363)) (node (lf 1423171021246464044) (lf 17046683768) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 1153003977911222292) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 810740302977712260) (lf 11543642156) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 1144040757645852772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 1646737) (lf 1135002772669693998) (lf 1646737) (lf 1646737)) (node (lf 61026184060967) (lf 12482723894) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569923) (lf 140754333990944) (lf 14698569923) (lf 14698569923)) (lf 7852433461)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 126457528238156) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311240331416) (lf 140752723886174) (lf 119311240331416) (lf 119311240331416)) (lf 2105598)) (node (node (lf 88521357615255) (lf 15436333158) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705591) (lf 112157703045196) (lf 69823216705591) (lf 69823216705591)) (node (lf 108202919607636519910162470) (lf 8560145015501272629268) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3473719)) (node (node (lf 1035923583082487942) (lf 102266258800686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 1130506869958737932) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 8560118002699601379364) (lf 7315693645) (lf 7315693645)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 9298122879135705120814) (lf 12416589993) (lf 12416589993)) (node (lf 5167947789) (lf 1022413882368851988) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 7010609521500759752752) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270128132100) (lf 117653515976709) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 113257214492726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307415701) (lf 1022420481317765168) (lf 119311307415701) (lf 119311307415701)) (lf 13872496543863466164312)) (node (node (lf 963857191810515078) (lf 113257751363591) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136297) (lf 138552693194836) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376087639) (lf 1153022669072302092) (lf 6376087639) (lf 6376087639)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 117658348355670) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 1144027563506303054) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 8560136009401529499670) (lf 66527500738633) (lf 66527500738633)) (lf 3342661))) (node (node (node (lf 565253) (lf 8925921287) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 12080414772) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491791) (lf 1130506870629826582) (lf 131406606491791) (lf 131406606491791)) (node (lf 811059) (lf 1153049060304551992) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 13691297868) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 140752723574840) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756220)) (node (node (lf 1270064574753816586) (lf 119855828041818) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916399648923) (lf 917604) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699579599) (lf 1153018271159943182) (lf 140202699579599) (lf 140202699579599)) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 981902374564741206) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 1153029267081691162) (lf 909411) (lf 909411)) (lf 3408215))) (node (node (node (lf 598057) (lf 94566053412871) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 8043735278220454035508) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1022407286104293408) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1153043564893814872) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 15436128358) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401673) (lf 140754334285892) (lf 5973401673) (lf 5973401673)) (lf 141304358887615)) (node (node (lf 1269901) (lf 12080889908) (lf 1269901) (lf 1269901)) (node (lf 12685107381) (lf 8486430127586663841868) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 8560009907512451268628) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 30239724216359) (lf 918828888695078956) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1135033558257041510) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153024869437767712) (lf 1958059) (lf 1958059)) (lf 3457381))) (node (node (node (lf 7379454317793767374980) (lf 12080701492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 14227767350) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972369477) (lf 1022420480512458788) (lf 48933972369477) (lf 48933972369477)) (lf 2023543)) (node (node (lf 1243039680132456452) (lf 112159246647372) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844703002650) (lf 1152999579327774732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260675)) (node (node (lf 88521357582479) (lf 17046945918) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 1035940072535146572) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 1153030366190682132) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 3288670247) (lf 117659421818926) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1022439170599796748) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 1153049058962374692) (lf 7315497005) (lf 7315497005)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 981883680853508148) (lf 3959791659) (lf 3959791659)) (node (lf 13758931085) (lf 1022424877485293588) (lf 13758931085) (lf 13758931085)) (node (lf 7584210993) (lf 1153030368069730352) (lf 7584210993) (lf 7584210993))) (node (node (lf 11611021453) (lf 8926462006) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 117654455762998) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 140752723509296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872496542763149099064)) (node (node (lf 14563877015) (lf 981901273039798279) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 126458199326806) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523604055) (lf 1153040261258608652) (lf 8523604055) (lf 8523604055)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 126454441230436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042054213) (lf 1144027563506401358) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807456308923179341512744) (lf 1153030366324899862) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260743))) (node (node (node (lf 1613957) (lf 1294469) (lf 1613957) (lf 1613957)) (node (lf 59927477723173) (lf 138550545711156) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998050958) (lf 1022439171270885398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007267) (lf 1153040264479834172) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 13825531982) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 12483166266) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022439173821022268) (lf 122609976533143) (lf 122609976533143)) (lf 17249050813)) (node (node (lf 14698143899) (lf 8053882887) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150619963546) (lf 15435956326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144036915530088654) (lf 8560145012202737745934) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277083)) (node (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1135024762163953750) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 1153011675298037792) (lf 811083) (lf 811083)) (lf 3391835))) (node (node (node (lf 1384583) (lf 927837189810274350) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 963869283820683316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1022420480244023328) (lf 6107586579) (lf 6107586579)) (lf 8121131109)) (node (node (lf 10134659219) (lf 1089656) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1135009369001164858) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120901705) (lf 140752723689542) (lf 8120901705) (lf 8120901705)) (lf 9445881521099734106334)) (node (node (lf 1319061) (lf 12483543098) (lf 1319061) (lf 1319061)) (node (lf 16980091067) (lf 8486457149184428113996) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 8560027921910960783380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440943)) (node (node (lf 56628540203047) (lf 954857686519414828) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 124805308178464) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 8560262115688654241824) (lf 2056363) (lf 2056363)) (lf 3424615))) (node (node (node (lf 1812062219) (lf 98962757812231) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 15435874358) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623764) (lf 1044959919126413348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8121147447)) (node (node (lf 7822230218758660702340) (lf 1135019265209892940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 13825245262) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967070875) (lf 7969660049559096819724) (lf 14967070875) (lf 14967070875)) (lf 3178761)) (node (node (lf 122606352326799) (lf 954876381304094798) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044462) (lf 7896161339924160348238) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 1153043560330412052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 3825541157) (lf 11677859886) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1022401787338113038) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p26368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19640768f789efb176c118822f0cb211ae235846d00593dee6eb854b1c7d3de62ed85d9011e3b827bbc6070ad90f261c983c89eeb022405e4f738d4a1a9c56e4f718be206f41204bcb8d4a1a8c5e54f6f881602d40474f6d87fe10fa7b5c05f003a073a35dc6a10d753da62a8860b0d12077c2b646338d4218ca7b3c6650bda1ad635086b48eaf1fec3ab4f659be235b416a8e2a9ec70fe472f4f618e7204d235bc6a10d6d39a61108e689ebf09142f14ec188b6149427b46338d6a3b04319477d8a4a1b1a35dc6bb0ef93d7616486589eb71a9c110836d065d3a16742863a9eb307d46484f459e8a01627abc27b05060d0a7aac0591e8a02623ebc7fb0fad13a628d84e89ea71aac357828307053d46303856a8e07202438180588f531ea402c4f3180b23cc40df4f4f8faa204441047178e2e205c7a6c74103453d2e08e80768e5b205c3964f37824e3cda3ffc81f0ffe18ea484c4a912113d267a489bf069226c27a4c34b069a28927a3c47b0e0b1c1402c4f3f9e7e1cc2391c8190e453d1679d87009777034c0824b8d8a2e146428d8b8c97232eec28e8b90970f147c2908b869d67047c087470d9d661c327a1c82f0edb20443b648019022200431d4f41902e1c5a79fc8090e893cd679a8ac29e7b1f843c14f3b90321c3279cc1291e6f033403b4f3586de2a12799c70d10321cba798c7490e013cbe3bf876a8e0b1c1407987f10e4d1ea638188090f511d2e404874a9e5b2cec2fa89cc9e57397c33385b30d653ca609e87eb86b61faa793c2c7058a1002779c6ab0c363bca792c6ab0d1a184c3704f0b8d4e0dbc3e64ec9819a06a2414cf0b0dc11ee640887b88f0b1e3c3c247e18ff61f82364c6a706de3b22319c8290efa1a8c3648633065d3c8e3e5854c9e4339fc40d4f1f88b6145c27a4f1d80ea0ad278dc6550bc53c6635786c10c860cea78bc6810c0e1b1a78ac3ef00ed1ce640b87389e271d1c75bceb700b13c463a2877590121dd23bcc7c70ef13c3e22d84ae9e1b1abc1bb86e48dfb180c37e4f0b8c960cea784c6030d8d1fb63f685c49dd31a3c36f4a5b8d5e195c16282c71dd2140a40ec66714b51be637c881c9db71a941fb85f31db53b8e05c843e8dfb1a943df86fd1dc53c1e357822b06ee186c19d864b0dcd1ef62fd87bc9e0b089c1ad87bd8142098237ec7bd0d8e1bf4312881b0d653c0e41587bc9dc71a9427c84f70b763b8a366c6a30d991f3634286ca8f7f1a84414882d0dfa1be440d87bf1e051bee37d87cc9e0713e427b85b30c521aca780c35b055d3bd626984ae89d317d477a86c689cb139403984e89dff1194233802c85631abc1bc86e6855f0ac403682ae899b1abc0a48ed0898f133432484c69dfb183c351868506e61b2277dc40b080e00b277cc6a30d02181c3644ef78aaa18541e286910b093b7e1ff8ede9deb3b5435c4ef386ee1b82778c5550ab207aa3f4c6fd0fd21712777c5c5103620ac3f447c58df61f12776c5f31ce3149c3518eed0d66206c37e87bd105239c2776c52707f2183435186250c521b1c73d84f49dd7207c3df4ee9881a00b2200c405080200b273dce7b0f7d0e5e32c808d072e03ac0164ee786ba17e412e4ee58b1215b2771c6310d8d3b862ab855900593b46234852f0a0514a634185290d8d1e8e3fd87a28fe7188c40e881f0fe91d6e2f58ed10c461d6c41587f29dbf17ec7524edd87ee1a8c76dc82d0df21efc41486fd10361acc31484f49db31a8c3644ed7817208ac1ba82929dab3b0441447df90221f7a769c22104e93b4610e829b04e90c8e19185c49d9f032c1594ecd8b8a1f0c3fd87ec9d9702841314ec9857a0cba763c221057a0cc2363c6a30d8d3b1609583289d871ef4760c82b10351d863fd87609d7f07a430b81ec9d7b037c07f4ebb809e07a430b8e8c9d730c6c02c87771d6f1fc43824573871e0f22140c04f0ae60a040f542fb807a08240d781ce85e30bc432182fa9d6b1c8c759c8190e85015602a807d01253ac615f833a9d5f192c32b84c49bbf0f841f18dde9d5b15dc1f58e988af315542bc85e29d5706bc0e64ea98416082412e4ea7885e0e4c1e34e5d885e3972752c6af044e178a751c61507fe178a000c00d000211ec1d14e99809e3a62750c04f041a01da74fc37d0c360e0274ec20306313a6e037806d00b63a660f6802b07953a5e02883eb00ed3a563108de49aab356436c8d549d271554355868d0cb13a4619380730b551d2640c87489d1b08247464e8f824e06a2746c04f035e07b2745c04f041607ba3ccc8170f311aee37e881b0d753a26113826302ae0d02743ce870d76206c37e877d0ffa0cbc2e0863a9d0f16c42da863b065e3a1640088110f013a0e03584e69d0318742214e7f90561df273ec6a3057a1a141988e6b0d9139ee37c882c88df11bc2814e678a9e19b42f88e669cf30afc17c4e778f7a11641d086fd0f5e11f273ac19b05060662739c73110121c6a738c6a30c1a0fe4363863109e939be35684690a5610242814e6d8cd217d41a686b49cd720b43bfc81f0efd39a615d832e9ccf06f42b14e6587de16aa731c6a30f7a1efc37e86f9103620b435985af0d8d1fae113833e8647207c3f54321864601c41904e618cba17cc35a4e5f8d4a116427a4471905620a2237c46f08e200b272ec393079d169603580710569168e2d180750b49) (q (ReplayFast.packedGroup 6 0x40d608f8114a0670324211503187fe1502817c20d03dd40b630d822b102d0e5e36b86d3072e3a92815c06f035140a676184f8a04f19d417a5025824e0c9a811c2bf05e93efe1ad8fbe84b309642f150218236043a80fc7230dfd407603584eea03718742f1501988ae11f280bc2270675405615f8658a0271ec43ea880108fe0b3434d501187c6081c3d4c7a908a5403e41686f90d6540362f686650d65402e1138eb0a01308bc803c2311dfd3fee22c8ffaa00b0f1421c50018cce1a0c26990010a99400e34686130dbd398e73184f50b6616ec3598ed50d8d3fee3338fa71cc613d44168ffaa0031f2c3e486f908e23ffe35985af0d8d3ff623884f51ff716ec3634ff98b0e0ecc2be4ff78f8a13da7fac58709a21a5a7f9ced50d693fc630b857c9fdf06c40e54fed8f6620927f5c38f078d3fa63dd87ee9fcf197c22d84d51f993f96309868d07d20fc42be4fe38c261a342c2857d1fc3083c2d64fdf841e07a27eec123063d3f6e23d8d7e9fb33bac27a4fd78cce3e4a7eac3a30f1a01627e9c7b510153f463ff882c9f9f08ac14b4fcd87423cda7e5c08501753f2606f810e9f8f1be44064fc5825613ba7e1c21b0b4d3f0632f858b0d313efe11383409f7b134c791cfa71e453eee3ea87c09f730d5c1a04fb78cba13747d3880d0d353ed61498295045207b27d9c4ad0f721f027d8c7670e013ebe115833a854b1c043b382a49f5b162c765c5ef1d953cde79b8e689f5720b47758e689f5317d435a4809840e07e44044fa79dd61be440c4fa58742134c22b866b08f93e8e37987189f43034c7cfc1070e5a1bda7cec08501793e6e1fb87f09f33186c7744f978aba3e5623e87b30fb13e4e2f986b29f2319747abc5f31eae3e3e76186b29f1b18647744f8789b2395a7bbc4b309d93d5e22d8f5587ee13d27a8c3f909e93cde23e8f2b8f621f0278fc0e3021d3b7633084dd0d2d0a9e3808767054d11b626384c508da043a765c3a10ab93b1e26c86969d8308642d54e898c321b7a21dc5d508753a1e1c783ca9cfb135434b4e6987ee397a5ddc0311ea920ae3578e8890531a84743481f80963e1a274c6a109d120663508f2a8eb70a6c3ad446f8d5a11ba40bc6ab105120462f48edc901f0dbc73e48098aa23dda403c6af1ead20163538e68900701145dd47fd8aa23d423fdc2171e6d1fe63518ec08fe31a9478f47db8bf63b2a3e9c36d1d8d1f3635187cc80030f74000456f8aa215ba2aec54f0ab903c601980f08ad715442b541c1806a07020e1c035038506fe01a81be874b00dc1d243a3806e0e8a04bc031012d024e0188092812b00c404a409980620262083c045020d04160228104821301140844103808a040a053c043014d02a602180a8815b010c05640ab808602aa0f1c04703c5078602381e081ef00cc07b43a7806e0e9a0f2c04703c903d601980f481e700cc07943bb80920eea1dcc04907711b2e35186ca8adb15442b647cf903e1f4a383c82b0e0d1ed641587da8f5720ac3da40138fe2004a3cac7f10f291d363f8874c8e231fc438847658fe21d9238ec7f10e391e7e3f887aa8f3b1fc43cf46f590121bd23c9c8090f251d4e40487528e632024398472590121c923c7c8090f391dc63c787708eb31e3c3ac47bb8f9e1eea3d9c7cf0f651e963e787a48fdb1fec3f647e78ff61fe23eac811101d1da640887688f6320443d8479790221f523c6c78d0f2d1f963c687e68f5b1e343d647a18f1a1e823e3c7c70fc91e2e3e3878a8ecf1f1c3b347558f8e1d523a7c7c70e9d1bce40c86f28f2320643c8473b90321cea3a8c8170ea118ee403863a8fdf201431d4709900618ea383c7fd0c7517163f785c480b31c2402c47018e0e016237fc70100b11bde37f805880271bdc00946f58dea004a379c6f300253e2e1d085ef0cd6106404882630372158a772c6010aa23b92197c6a7065d0cc635383308d671a8435946b98d421ae2730c6a11cc11b3e35186ce89f31a9427c44f58d4a13d227bc6a509ed13ee35284fa8abf153c2af45618a9e15822b1c54f0ac50f2602883c89eeb012c7ba4eb3809a3aca782c5fb1e091fae35787ea9e531abc7944f0d8c363c32774c6ab1dd10a0610582809d77082475d4ebf809e3afa75ec03b1d7915ce02885729dcf089c7734ed78c3a3b5a294c60d0a513b463568ed09d631abc7584e5d80a23972753c0511d4d3aae1048eaa9d5b083c75641e9809e07a20f5c04f03d507b602781ec83e3013c0f843cb80a20f2a1e7c051079d0f1e02883c6879b01441e646e38d561b8a370c6ab0dc11b9635586e48dbf1aac36f46e78d561b9a0f7c04f03dd073601e81cc86871abc1a145038d5a140a0dbc559036d0e662ab8398817f012c05f45858aaa1612088c04d0221044e0268112822f013408b4115809a0452060c04b018102ee02580ba817b012c05e40a38072028a07fc03b01fd043e026810e8b0715542c145818aaa16022bfc5550afd15f62aa857c839700f40e541cf807a073a0e8c03d03a10eae01f83aa875300fc1d443af807e0eba1d6c03f07590ec601f83b086771abc19d433d8d5e0cf219fc6af067d0d0635783409cdb1a8473646c18d521b027b9c6a11ee52f2e3508bca9ed700f47b54ef1809e3bc27c4c23b046e343a7c3c0bb010e3e1604485e29f0718847074f819692280c14d89d29eff) (ReplayFast.packedGroup 6 0xb542ad887e9073011c69a80491a86303c6068839023e12e41f491af822600a4073857b079520e60238d35107208341078d3b235e351241cd1ad1a5e20e469d8e9b82360c9a41cd1ad1a5e046c6a280471a6a01246a18c0f181a20e474d91b7897e15146a34e9b82263a6c2bd80e6a36b102421f4839a35a34bc08d8838a35f46bc6a44839808e34d40248d43181e303441c81ed004e06d48d98112907335140238d350092350c0268c0f181a15dc2bd8d4901ce1a540898839077a01da8d9c4bd098619628d8cd3b235f1a5447051ad8a96351274cc07300e23a628d5c20d03d946a606f81190225469e0248d43022612fc25c8d470a8e351275ec1191d7946960d781caa347082c10c8582a1a7116c86951a1858a08bc19d4fdf8b0a3f7c2be4a07889e112c503519f8bf6098a8b4c65f22d1067e026804b033d296e0a4846f14b54676118834094b70524118834288df195c52d42318bc208bc118846ea3371a1476c5199883e127a83fc46120fd465e405869aa32b1a0c22d8e62a3273fcc363519188b646328c7c3151c6546363598ec31ea1462e30c853d0561462633e84d9230f1acc7e38696a30b0f1483d917f099e1614759820f2307009c0f451818a5a1b9a3dac7b51035296e281840f14b545fe1e2869109891df6341877ca2fb13340a485e1068545ee2c986969d4715547514fdb9c9e3f6c72b51798f0a20d476c517788063b423b1c2a101263cec3b14fd38d2e3f4c2b551759db216f419744798ed21f5440082dd08f21a6a3fbc7d50fed45ce348857ca2e342f476c47d98fae1f0a3d2c7a50fb145be1f783aaa2db3d448b5c7c5104a1ae2803c21f065d1fd632b9151200e0d023e7c7cf0fe9435686a882ea2d3164c2ae51678f9e20328b2c4711db1458e301851b10221b1a8b0c2c301f20bd28afc5890ab9457633483490d69417e357905e8fc7199c35947719ed2077c3f187710621456e16a81be81cf039c0728658a0d30ffc30e9068a2b30ee438fc7a10e3d455e8a186f6a2ab034c07a51538b8e17542115151858a08bc1a0514f81e2453618c914b8ef21ca28a4c03101ee1c9c3888eb7000602528a3c11d228b083419251438e5a040a826c4e509de01c482685aaa28300c437b513f806201140698704a27b0fc42d5513b8f421cda220c47b07120e8a21dc43b08811d9e30986e685471c043b382a2a273152c72b513787461e3438a51358b5644ce03884eca263387c2168d36a25f01ac276509180e24242896c103001e0782895c217056544a61f583cc9edb18647b651278c360dec37250698bf641a2892c12909d9448e0af8d64a243084413147f38bd21fca88fc5491c4944761ec8702a23701d41594fc982323f2288cc1ff006a011475b5117843612561f885ac890f121c24a86588e131f8438450d78186435a88ac7250e35444e0748658a223034c079510181a64402887c5a90d2213b20d8c1b1039d443610481e8a21703c40058092a21312e408951078942139a882c70f0125440e06a80f2a203200c87fc72f0e4603ca87ec00b012943ee3a78728a1e301ec87850f99e761c6287bc0f12152041287ac38f075943ce03d80ac80af015c11d82a0a1e302a438c8f3b012943be04080c3017943b6317863721d73b64874ce6b065d439e20485330a05439610881ce8fe71fcc35950a79df6429a871c67501fa0bd417c90e18426073286fc0cd1d1d437686480db0e361cc40824f15807e3c52610c033006e308286dc6af0d5243667a48a3f13a60d1c56150d78102028a86ac7d50d31434e33e84d90a2e12b2868c5af1db13a167428804a19f145c71050cd8e0e202a865c0db0205432603f80a89abb00cc01b80351ab9431e09182f89ea7031c1418f53103d43162d786b2a187047419350c180d60c9a85fc073064d3a1e1f38e86a17b1f5441750bb835a06fa85cc24d039942de14180c705593c6e357822b0c3a3c6c1a050b38bea1ae2845c2272166422a85ac227067d42ce3218340a163115c23f50af82360452856c0c5018142ae07890a98e461cba853c6150bc542963398359057e1b042e78340a147142c596505d86ee4172850c22b20c1427e1008eb6a13b0ddc1158ef30c960d0a84dc65d0d6d42663338fa8a12f0cf419f864b0bae1b8284ac5ef20c5424e3888726a12301ac159508f84560d0a846c3f7083140b61bb902ca11717e41ae86c0a11317cc35c508781c6044282dc22b20b63eba842c22706b60cea841c833104a1b3436585af0c4a1aca564cad1088e2b22840c5d7068541fe33a8658a0fb1a14540507b8c2a1a441e2857ca0f306f4336855ea0ef153c400507586922012839c60f0d9941c633386b6a0df19cc360506d8a1e2c4a835c67b100141a611185e293b317cc4ec506788b213da832c61b06ee1b9a831c3a10ac541861ab8eb0a08f0d5c823505f857e3df4758502781fa409a82ec22b1de640b4325905b82b20d0a82cc6b31daa1b2a82bcf7d068140161ff8615200941562df84f4a0a70d0c0ac833aa0a317d4359504f8cd2199c52c504d8d2216125edc6850cfe2f6a825c4d5095d27662fa89d8a09315443448800a08f0afc19e47bf8f7e1b2a822c67501fa127a821c78720831c94078503f8e0e206a789cf13034540f603a807109dd40ee33f8fb69deb115c77a50398cba3e4a81bc5e104c1))) (q (q (ReplayFast.packedGroup 6 0xbb407c83531982312465c8bed194a00dc1ef91bf040e1c3c38180470082321c7bc827f03d50d4e2fc83670bb60ca413182a723761ac4288850f0e2605541658557075e08cc2bd83528f130c0c18c4353989a2fc403e835301261c443c4457b8d6208cc1b382a70aaa17e42d185db0652098c10891bb0a22143c389815505da15ec8e08c528e270b2c2aa85a30aae0ebc1198a6516ea1c4c5f8857b8af615545bd47138aae0ebc2aa8713183e15ec5bdcb39166e2dde2c68b348e271c4c049800b20852dd65fc8cd30e26299e20b80988e2747343894a658aaa168c6608bed0aae0ebc65c85550af62994533841716d9299e2ab83af197215ec2c6841716dd29962bd841716e115ee2aa857b17520e845bd88778b122dda2bdc5930b162dd41d08baa865315542fc863f06ce0a9c2d185110aae143c1d785db238e195411986b102ae026c0b3824d05f230c4194857b237a21dc6608cb914c6156c63b4a638aaa298a43bd1bd0c7e195417c91c501a221dc770457b8aaa32946588c750af60b5c531ca6314ce16345324c318aae0ebc60f863f0caa0be41948c19237a3032194c6530caa085c194805d023a03b47704c1587c60f6c6694a6d98e23d6463f478785ae42ea153c5f90c7e0d9c28885570a1e0ebc2ed91c70caa155411986b104c209740ab809b02ce472c1538931042a3a4417a42a7854e3d1c6418787196230a41098c308f0f46bc5368c19183e305427583df008e0b2c381878706a529b68d78c3100ea017c03882131dc213bc6558c8501a229b46574c318ab2073c16591cf208603540698c30a39f013477080d1208547363c58352a397176c2aa85591d533aa40f64f47a35e15542ac8cc1192e32946248c1b1972081410984eb01aa0f7c16580f10e4e3adc02381ed190d0a9e8d786550ab218fc18982f5039e3dac17d807500e207cc77084ef01a20a9c6608c1b1972321c65e8a6d87be011c7a342a78626472c8e682a714d947361a987870eea1c9418e80f10d2a30928e5d1af19a630a46488ce305a603c402383dd203d472606180810175471e01e803904c547168de9043a0860d4a8e1ceb70d2a1ddc18e51c1998219542ac863f05960bcc1a990b90f122fe438891bf80fa024a8ddc55921c9305e092849309dd0a9e8d785550b4646ec02391bf1852305c1f18621054d46fe2aa85a305a6330465c869508f62ea2536ccaf197a0b4c6124a6b94da29aa8ded1bd18360b4460951bd85a60b5463b51bb990e0b4c60a51b98a9632f2863c321218e0c9a638c20103f631c2798c1ad1e6146de3928786a36746cc37f510b8e46442a8d9c72301ed46c624d841f075d46be0198037183d46b614182b2a34f0bb427551478a96338a884c081017d1fde3fb862290af188442b4c839906326c0fb8c90990708140fd8c8291070fa44414c6999c2319c2a28c6899c3152c2a48ce09f33152c6124f9782560fa42774f438e66041274dc06d00d60ca25d6c07300ea0ca25d4c55517622ea42c48bac9d3316245a04cd58aaa2c54587858b162129b62c48a6c981b28c451b83a11459253e8a1874089d7156427549458092011461d493f8db21bba498c559124f08540e749238bde0e847cb491799aa11ec67348e18a2e13de22d84f69143155c24783ac8f8f1f1c38048838aaa155c25983ca90af09b4151483999ce152c636457b98ea156c65544eb8426073a24ecc5d18ae0b54608449999b633842548c3e891b180c33c8ed885df01146958839008e34d48a38d3b181a303c0248d43114215ec24c80e70aee352417782fb1a6212746a284eb0d2a220c49f82d505a206f46938d3d10ae12341ad865910ff06d4164449d808e34d46068c0f0092350c450857b0932039c45a44998092350c0238d35114215dc6a4857b10720bbc6078c0d0c86451c17d8d3b1a6212746a284870932350443f8d2689d735246a084eb1a6122860238d350092350c6078c0d114207b401381b511c246cc74c811291c301246a180471a6a22840f68027116a35147468d3110720bbc8a38d3b093a35241f585a8893b13ac34a8d411106127416a8d26916b047c88448a1808e34d47468d310092350c03a80711142351425c83cb0052044a450c0471a6a083469d820f1a9201c441c869511060b541688d271a7a037c0ae91a71a5d20e617780471a6a01246a18101181e303433a8839097e12e48d98d45056e06d415f88e103da07c4107820d1f32352469d8695114222d44a789450d0a0dbc1888f431df123860248d431072011c69a84b91a8a12fc6a38577078a400c6a488e1041a34ec34a89170a42253a470c0491a86011c69a85771a9220e425c8d45235a34bc74d91b09073011c69a80491a86238441c811d023e3a6469d8d450aee1a546a4483990720bbc33a80471a6a01246a18c0f181a46ba41cc8390092350c1f483e700e60bbc33a849f08c2119c089483981fa0bba275c6950ab624fa177c0491a860bbc25c91b71a890bbe0238d350092350c7568d4909d63514177807300ea0f9c0898d4101be349c23d89270d2a0c9c69d42ef89d635140248d43008e34d47568d4905de044c08e8d3b0d2a249c269893085df20e401480df1a4e46e41d68d4108f6249c49186950ab634ec1778d30a373011c69a91471a761a54493847b075a3502275c0491a86047c1f484ea90ff) (ReplayFast.packedGroup 6 0x4b1603885aca587169495546878d0e20023fbc5e70b261fdc8cf52c18aa219ec94e422585820892948c6130d1a15fa23cc66108f10ea61f683a8844b089494852bf8b9a1784131504b8cfa412a95ec02902954aee075814aa5730dd485052b78bee1fb295ac3910821402e1aa900aa18301b486052b386ee08ac19f4231846211bc1a052b18686175c2f086e70c92140a847c377211d4abe22c83f709f51f3e2f3859322d21f3c31152ad8e0e1f42955c217064d0eb61f683aca5530e441d44eb186ea3ac2953c67d09aa1a6a1e1c051078600b2952c5d50a054a8e22c84fa9d5f3abc75984cea54304f419e529f901a4a7635284590ffd4a6e19382f6a5330a5c94bc0c705693f66118846f06853b8e05c819c8efb1874771476f84560dd41a147618efa116c2928fd9105909d618682750ec21dba088c11d02213ac61158eb0815f02bc21d519d8292467294ac0df02214a4e2de8ed8953719e43428a9a8abf17b4332855ea4f700f4033803b00ca0c9c178502987ee40a4806439580560e5493d5291838e06da947c13d251b0afc7df528b844e097286ac59321aa1232944c58b1ed14a1e1f583c6a33f19b42c99280a1cb17ec8cf90e504c14a1628a86de9e3317e41138f188eb30d3410e829b1cda3dc43ac88269fe73fcc76c5075a2ba3c8483a52838b123da2803c2bb068e401a940c3150cfe1a62826c3f12099429e2aa90a6a0af1abc82b52798bba49e2807c5e9201d49de2f49276a3cb0f4c8f2516d8a3245b2887c3ed221d3df63578f7ca2f31a148bc525f87ca497a80cc667203148fe33c923ea26b0fc489a47718d121dc2876c5b721d93ef628b8fbc9e6f116479b4fcd8cd63f323adc6050eb549f615e927ca4f7184c93d519b8c06466a8f0c3e723c11e1e0fa878688830f5c220515b83fe456a7e0c67b1f8149be065926ea4ff08547ba520f841e483a832c68f20c942ee0fa90baa2d3179c8b44c71831631c2845c35d211542e610890b890131a0440449d98bd227623fec6810ff91f4e35387d285df010c17750f587ce43d2884c0c3221122861f688a08ecf1a343b34feb87ce3faa75dc1af1d7515ce1f385729d5700f4755517986de45e4364527d843e0dbc197527b8d1a3f7a93cc0eb011a052a807d00f2335494616192509e4f10047938141068149de7f9919aa4eb1e1441386b6a0df069c0d2807686c70d8c837527389f239ec36752718b5e16d487545818c2e1602937c211049a0ad2936c18324da18747e5526d83063e72935c07500e607a4934c0270225499e0228702a4cb01d403782b4a4c70034056428b845a0a2c7c252618c3a10f292fc2070e051e4e01b87930e0600241d1525d818e3f2a92dc70d0345496616a80f6a4af3cec919525584da30627f1cfe30b45494e3b287468117023404585e2a4a30b04016524f80560732886c1af22193cbe15e83111e5e0cba80ac6af2029493630d837b0dc1492e16082c31df549267df8ea52423050c0a08ee0a25f432406d9210941b3d0439680a90016040a14ac06f225d0a3614a85d7051918b630c861b0c2628322e2c62f0c5a1712923c8350d99491641187d70ac5490e2ab83aca2bf179c8af5241818a3e7291fc65d2325203e110880ea47b1ce439050ff81a643fa8f7c3db0712109c8f7523b897e044291ccf3b240548de11981d0a46b01c403681a8a2270f1c8ef83ca81d703ac889523380f60252918c38923fd48be01b83db1d6d48b61f48076a45701fc8eb51e9806247a2914c4132405489e0bd81a8a44b10d40bf90eea4471e8402c52218826025290fc475220d487603e9204a4371c143878475012a486620983a8a42f01f47a2920484cb04a4277425b84b6173c132521587e213ba80fd01f01e9484e16581cea42339cc08151cd82524732907c57703d948360958326a4170fc4276494f929e068a904d1f501e1481e1c783e70751481620b8094a40701f404a52018d1e14dc8e251ff87aa0ee218dc20702060c6c8fec7790e6947ee16580f4a1ff43fc153508782de421a8fcc07b015147de06980f323eb1c8c8f9c743034547c61f483c6a3df12ac1dc51ed842a3a5a8f5c6190dc94476024911c802b005400c8076a39f061c8e7510b9e76442a8a5d14b01ed47a60228f12a3cf0e441d551e580920e247ea51e38b4a088c84851e1871e3a1c1e391df8c2a15fa8e7c4b7239d47761f783aca3b709cc05351a5841246928ecc7450345475e21480a88e0b00cc38251d580660f8438251d383123f2a8e8c253055d473e08f9086a39b00e40648076a3970f4c1c483b907461e443cd51c58c321b9a8e0c37b03d1419629b90649f1b14dc7c651bd84f60a1c2f151af830e421a821c0d505aa03c2815c239012d1e260fc87889eeb0fbc2d647018e021de418c4f5980de01b41d68f478056073a748c035008a0f9484f4e8388623dd2652c0e31d65321e0378e82990704a4815912498ff008c05d4c71886a3e72629c3e7086a3faa618c03707ba3ada60cc07f014d2eae2548c409753152c5fa4b7b806e3ada5bac0851dc1252e2a58c509207240c227894a94cb25dc4af836f12b11c4e2a58cae8af746f463a8ca505ae30621a9c15702c6311a194c2d301e10a9e069810281f317e41b385110aae143c1d785db238e15542ac82330d620a9c2d1832904c608448dd871302aa)) (q (ReplayFast.packedGroup 6 0xb7e07e831325de3eac18b84d10ac20e6c82241c18cfe0c4418a9281061e0c3408281fb0e6a1cbc39180f305be00d45c281c09f5719fc34b83170d352d96868845520b21acc28a881b0a0611c473f8b64862f1a542a683e3062d2ebe92981a296cb3b640979352924f146c82c4311808e0114188491f835e249a279c5f320b23e4c86884f3103611c473f9292923b19fc3308b5487170dbc15e844f16ca4d0448e891f07152d962888b64974b14e48bf4b8f8cc64a025c2c67f061a0c3c0ed908c862f0c5c789438b86de123441887d7105e19fc15e86a70a9e197c86a916910020c5c228838b1fa92d5615e86a70a3611649ab4a438cbe45ea4c7c44b089e2d523c0c44f14851d5626e86610cfe0af435384a10a3e115c27293671e1517067d586ce8b7b0cc42de85c324e50d8e2fc836283c70d140f187550b821e0441acfc1147d17061a2875503c6170410f927d22f21e142ff86070c1a20d478585150a3e146c5c2898f16611e061a2836f057a19fc3c087d50eda1da487585c1062a198c94082dd05b60c3c18681fb03821ca488841c1835a07024c7c409131e118c994498f975e2e944c784c5878a13125c2c51b170a14145c74fc186c2274a3aac67f0cba49c23a7c51b1ea9078e0f186630b820d9431dc50f1461078e287834506de0af433f87810faa1db43b490eb0c760c5494082dd05b61a6c187830d03f606b426c936910061cd40e0c7550e9e078c7e081c0a6d30d142e0821f22f2180c589463b86ca28c42e0c5c1068a19849b4836f057a2d249a08b3a8b830d94330834506de19fc15e863b0b8211642858a34a6e70f142675077946a28dc22c907694a71834529536d843e4dca9b4c67f24e128463078a10a4e30af41b792710d6a4da49b653738c0645e29b8c6910c2e15fa121c243049e178a508c60d14214a4e94983308e1315443848f688f67153c1d087b2901f183c407536f827204340cd44778faa19842a78476a6db49c47f9536b88b243429b4c81b0b7a39fc364475b8b1a077c3ad447788ee20028b9c61722e54d8676a900ca2cb006c9b046bb8d760cba868d0d10b6216dc8b286b2a6cf20bc6728800a4ef180c93b52b7857a4ada9b2c3c30b094d8e2f486b2a6c3017407f52d78a9e40fc80645c1862a0dbc15e86790d4e1e042e092d6a447488c8ff5341a68212329aac4690a564d5473750559042206c4008f0320a94d7e33f84d5254e0c14257535d9f263b5429444c58d2214bc23484cf098a15f479ec10b24291f4e3e98f3d1ed14d6e301900ea6b311a42958e6f027e4d5299dc221267511de330859308ed4ade10f834b21323c8419743f587ea4ada9abcf0b105e20042db92749f5b19847d653558d220f148bf8ca5099d4d4e2de8330a6a3083c0f7534f83be15b29a6c1490a5e11bc8be534b862a38ba868c6a10ffe2004416882121a14d2633c8f08a4eb1a94363882f24ea20b29a3c555268b168c67950eb86e2183c11090ea8eef1e7c3bb534390021f0427a4f2b88fe3cac27a53418b26153c33c86a30cc220c441787d70faa11dc400533f817218743be933d8bc20a4a360c67306ca1b0299dc61107ea1fa296ec3f925b93cfe37086e30c321502084cf3f02114ce62eb8260a1a343443594ff5a0f63fd48bf53379ff21f027b1cf8f1ec53fe633e84d508ae1ee43ea84ad1ff239f284cc34b213120161a488049d873b0c833533590424032999c6f11e4902f606280bca66305147df53158d1e493498a532fa62a3ba409f932e8f2f17bc3cb532f8baa4c92996c68f0cb14c5698a8e9f1dd14cae37886dea653056428153278de21b8a992c4690a5a140a991c1451cdd460601e803b05f1418e34791808f2f0c4c1d086610f2e1ec48318ecb03721a5417880ef09054a5608c92949fbf0f1434886151fbd4c863e28e68a58305243b7527590023bac82a463b8d4618ea8bac5251ff545968b2881a8f031e048ba463b8b8218ec400878522eb20bc8ba50ed9df24b0441645c18b8243b2402d27510094c7e71f8e3b08f635b298ec07b012d4c6e1f684ee855b082c156531982ca331298bc145208d4c56347852d0dc5446e037911aa62714c474453118a761b8a987c47910413ba62968ee8a56314d41bc814925614c36347853b05614c2e15f8357260949261ff84229e4f0d8415f822724921f6c0e38f26a157034c855530986f614f48e2530786ba405a962d21507e24b12982c3771f5d4c0e309857ca6030fb41d8508da11a0412979c68f0c364bca97fc53d0ecd4bce29d92f2a5fb0de497652fb8d1e131297cc3791e514bde28c8f62a5eb186c979c37b0dcd3f3622c8fcca5e32eb47e247f78c0a1fda977c1b905e1412e22b904aa0d715448354385827a0e12976c13d208d4bae2ec8658a5d3494432c52e78ab60e927dcc2bf1f714b9630e843ea5c708ac970c375067d4b7e2918f62a5bb18443f644778d2e11dc8b452db809e01442c252d98bc2097a96bc67f057211e296ac1af03d515b6300858d0cf615b2855d0ab02054b4e06a80f0a5a3035409a4481806600dc24052cf8b1a19ec34c46878aa21a1a7aec02900563d72966c4090ef94a7e077847ea11b004c39947a58f4a42323f7c54f253d1ece23e87b30fdd39f63308e7ca54f198495352c18cc24b02965c3a122d14b2630e84389cfb19f473e52c780e6) (ReplayFast.packedGroup 6 0x116c2918f50a00f157c7a7900c9f8f2ccc0978b090a320fe427c87c5104a403459e4fc19e8a46fa7d6c0d30e093eae32e84d90d353e2e1a48a40970b2e14099850d16963d6e2278af69e330f7c9734ee38a364652765c66b21293a7e34793109d0319ac7654db18a664b3265ac5f120f1329e1ae8f1897a73a5c03b804b08752f3e0239156872f1abc1cb4b978cc6404a5c2c31102662c625b9c08925692d961b6895291cb0c5452047358d1a4c0a2d8c5b122b913ee36f8e9f0dc50c46188845708b213ec58d850915d216f62278b2083e306cc0f843118622137435884fb08ea13942de86f119c916f633083110cfe1a9c15e92d71002208439a43f588a23c4a188c4dd0cc219fc15e86a716ca0c445a485bd16750c4647285110a160c442a7855115da2ca459a85171f36184c34693368623198433f82bd0d4e1ffc1fa87b7101a145c9af831096cb13ec580cb21164a113c2888ae8948b3bac3f8491d8092011425848e589f61984099867f057a1a9c5938b4b08ae13542de8b3c8f671e34577844716011e363c6900c89f713ec3d9832b265e142c37848c18b163eb48b38edc88bb185422e478d8b161e32407c06f20391fbe05c8e808f6704cc4bb8133169613ec234813f21ce112c584478d9f8e3b722a9c51115d513ee27d8553165a1e343788f8d0f2f112c57e478d89f6154c288876b889e2baa1fac6a70cc22cb426e85bd16510c4633f866108b2137415e86a7253a1c1c3b587cb101a1ebc18883f48aa7198433f84590d4e0af42a992d70d621cd441090552092145437885191f1a400c58047358d6617de2f48b368aa719fc3308459057a1a9c2fb8b4912ea1bc429d92f32006280c2a98b428bef19fc15e86a70a2217da379c9f10536270a2fbc5f70a9e2cdc2278aec8bef137422c8661253a200440687c11dba4bdc2c385f7166e2bfc2c6907b166917de33087b30b262bc22dfca3b13ca0a6c4d845538b1a1c2227dc133166617dc3308475026619fc15e86a708b21374379851308261cd42d885bf0aa62d443f1882110361ec43ea8f0308fe11f476e869b09f60f7c1d2831502621cae3c6872b01e11cd635382bd0cfe04cc26e86f308b21984383881b0e6a1f8c2f48bd08e6b04cc33f82bd0e691db615e8f5a8e6b19845ee8bd30fde290a379c4590cc2153c96b929d17ba203452146c1967a1ecc57b45f782662ccc099867f057a1a9c28886610bee3b74406929d0a9e2f442278b728bef116426e85870bee2f445b9858d088e2f3c83d8b968bef19842c987b316f916f62a790cd148513ce59e85931695131606990f6891b088419741e38d224dca099c1e306de04cc785848d061d117e28d8b0c8717146c57e41e38a160dbc33f8133091a0af40f1866108be0e2c9b58b2c8717117c099838a88bf117c0f1866106de19fc0998ed90c1a16bc24682bd16ca1024581445f86de19fc0998ed90c1a2c1c77c8b4303c611d42ff873508bb13149aa438b9e160c3628d8b3083c70dbc099848d03c619fc76c860d0b5e3c2c15e830d061f146c596430d8a0a2c5c57c840916c9078e32e8b488267078c3308629026620b477585110a16143c18641e38266078c23a891d0a160e2c59641e3826614440f182bd0cfe0dbc417876d062220cc37d882d1dd61f5441886a70a16143c586830d138e2304573851b08aa18d422d821f0bee0fdc18b89671f562c2c3f68af909a214e4303917f16210c36586874f15cd078e361813303c617e416fc6ef0d81078e0f18133105a3bac16f86290cc2198c2888a450a161d3c52b42df861e13c419081e3105e1f543b6882d06de1b0c33f82bd0d4e0cac16f907721da4a7418a92810a9e329c18692a70b0e2c7459a837f03a64dc216fc7d505bd0c3e0f1882f0faa19fc1878b0d146a0c54198c4dd0d350c3e285813285bf28c4587919f1625078e287813383c604cc32e82bd0cfe0dbc41686f905be4dac8068b0e85bf20b437c82df201a2ca216fc5090cba20b437c8f93201a2bb20f1c1330cba0dbc33f82bd03c613cc9b0850d15d9078e09993610a0a2ca20e0c6f9201904ce09981c083bb0e3c1d54133866204cc592882d1dd63e6c2868af4826704cc0e0c331123a2c5a099c47503820cc423088e502662cec28d82bd0cfe0dbc417876d062220cc37d87d510621f5c0f1865f05bd04ce416833108ea070407e88e50d861bac28d84a1057a19fc1b7882f0eda0c44775832b061e0774286837f14062bd46b8880f1eaa034c099845d17090776417876d06de0af433f830d03a60c3c416833111ca146c25083110efe3bac3ea850d15ea16f47aa8133026218a422e81050d321cbc2c386f326e207745a141c18d861bac198851b09420dbc1908ee3147e1b0c1958381105a1dfc41787d50eda1da41b7867f057a1a9c18a8663200e38d465a8801031a117422f8db1026607023aac72522210cc61988b310a0a1cd636186eb164a1d5458b433196762cc42a7882d0efe20c41b782bd0d4e1e5c10f8331025e39bc28487348f2f1a9c15e882f0cbe19fc2a7880108aa20c43d187d703c614143cb852f027e142428185cd07e6178458b8af51f16274a3cbc6c30dd6078c1b7832b07023b8c284865f105e1f5433f8b1709ba1a6c3cb8af49dc70c849a58a3e8e6b2bd418b8b068ac314e477143f589023eaa18bc60d07e9)))) (q (q (ReplayFast.packedGroup 6 0x19e43678ffb14f51b3e5d083178ef619d40998317156a274c367831717ae0e9433a864315ce2c348148edb025e3bf43b789f493a71dec36783a5062e04cc5eb86750c862ad4960900d103611c477e89f48d9f2b8c18bc77b074a19cc761831715ea2cc426e8fcc862f3b0c3bd81330ce62b0c7618bd70ef619e41d2854f0ce6190c32092c102924a348738a111e7a1b3c41886a315ea280c4e98317160d3cf61b98a029d871dec0998bd70cf20e9432d86430bda3b0c79e8ff5258241641b989f09feb04cc5584f3d8bda196c7eb905910360dcc23886c70c1a3cb45598db113dd3cb632186412582052487389f29d8719e47fd85ed026641641b58373157242844fc4317843a0c5a744c44716d52f5e5eb8e698ce625d25ebc3a517ae2f669b08f1697af0e9499a83a526c22ef43bd86791ff618f436385ff0c1a25bc7fc896b12d24d544b24bc9a6c21b1a5e1c29f0e012ef633a8966974319d453b4b9b8cf24d2485e8a4295c719d43398b16903314e440c4aaf8bda1f8a554c4d3216108d62e18234953705142814a938a6a4bd24d6c22125b926a603981a88ffb14ac929460788ae134c23e45a187ee17bc351854f0fb239a43e187d70fda3a04303820107c616823bdc675162a2a4c5978509135a2aa43bd851f0ffa2ef45cd907713511ff63fe83a50bda1f8c41187d70ef62aa428f89ad0a2a2a6c2278b5895370e9432084090a0604fc4cb897d15363a044d3c589134d26b63bd852115511ff655483a50ce62f645498bc90a2a1dec320851f0a4226b45e18ba121ce2a6c744840902922f5c57187fd10623be41b78aae8ffb190431e87e10ffa0ecc21c84cf087602bc9364aa98ce62aa45a64bb18b46396a554c3a5168e179c3f1877b168e180c40d84711d861b1a54dc67508b92a4e3bd867515262a6c5d890790d0a2aa254dc77b0a363cb43bd8a93074a19d4806881b08e22a6c7844f2d95261dec7fd8ec38d0a2a0a5aac68516a93a262c3858920f62f5a59ac68322e91b3630186cc8ef71dec4b94b1d8de23bca549c673169929c615e904893af3b0c3f1477b8ef62d3a4c0c4d31c451dee1d286730cea196c31e86f1249a1dec3f2898117362ec45ec89a18a3211644c9c5ed2319260631e87e5074a19cc33a865b0bce2c545a68b050bef11642fb47e58a7a3a223bdc6f1169a2d1c80688230fc22cbc29a900315062d049418a008bef14648c6459f81aa48221d2c3a5167110663429270874b19d458784190cea190c59a83a50cf241e459b85e90fc6208440d87d508e24294784844b0a2a26042cf8b292582275c22e8a928b3f27ec20c83a50c1e19e42cf8ed9105a1be42fb87e28b3f0e9430784dd083219e459a85650596196c1b5837106e6264c363882f105a1f5437c8edd0d361f8c10383e30bd2167c18c87e50ef5264e1d28679083241e428a8a71101a1be43f185e913422ca44c98aba94e30e9428f85210a2a19e420c9079166a26045388b29132723544698a5a930326044c9865b0c823fd2569c4090a052b3e1f582150b592a7e2f487e295272b3c1888a9293af2b4c1888a9e903341ec5d28f3d03c50e968bd8419074a206c3f19071068a3f5c59a8b3d0bca18f430992db0ce649ec5768f271e590e961d28515167a2cd4339872b8de2400a1d2cf0313ae137420c82cb0cb62ca422c881920ce39a427a882107f61ec423e847f07b6035439583a493af106431e8b35167a184c32d8b1d1ff220844eb4b1d963a49ce296925293af3f5c82889d6a30b18548c249d78c86275a241c033006e120a4ebd3310a12275a929c6430c820d5c0a283410bc2140a8bdd17b15752cd659a865b083213748b38b36a32b0c4455e5187896e13928bdc31114f9459e33d85e90b1a461a3dac5e90ada1ed435947c78c1a149c36344198ce62cea11ac235083116863e385a08fb339a43ec8ecaa2bb186421c512d87d20f2a87bc2a50406081434c50ed82be127a7c7c5f30c6218947c78f54a1073b6c84186cb0f8a18c43a750eb81164aea86ac0cd056943468499110a19b02140a550a58a3e1a0c7845095827e439a846c6790d8d41e628d8ffaa0ef04fc737501f8d9a3e9c4164fdf88064c92798c1f51e611d4e398875322593f1e03d80a69f6f388c6b2847b1c393eae06a901e9ed31c9c07a40cb81960ad23d2c13d0edd1b0674083a10f4913ce5c28ac509e604f44bb44f389e62d445c28ac50cfe143c2888b190cc21374377850b1666116435290a514820ae436048e59cda2752279c4f311ca111c57b4f1b845604f497048e591ca142459948e591ca275432e905110363c0c27992f7203923962798425170a2b1433f82270a122ccc2868b190a323edc4728fc71f710e1684283851f7d13ce584865d170a2b1433f84f315ee3e4c41188210fae1f545a58f1b1ed20c4c7518b1925962cf27b4cb4b0cba1a649678587168a41ec7d58b269e37197433f88e50d321a6c9678587168a136483d8b269d470d5c07e8675204513ce584865d1e3613cc7514f1b8d6617a45a54ea38cba2e14562867f104620843eb87e10faa2e3c34c8a4106260d5c75185cf1f722cf42af81b902aa0bc2751cb85158a2e3c520835707fe1abc47888ed1d4608ac30e8f1b2422178a751cb85158a1abc5028f69168a3a8c1178fdf164e39f480ec50d1631406e115901aa027) (q (ReplayFast.packedGroup 6 0x1a842f68aaf25ae208c41087d70f621ee43ea839f090624742578e7d254e166418087008abf2f543048b9c83830c342af861308ba14b422b877b0cfa13541d286730cb614244d68697124620340e08af48abf0c3429a86730c7a4caa296c45d061a1dec1d286730c7a261c4f5878d15260c442968a130e562af2296c55f130e0c343188fdf0a5a18b413386730c7a4c9c0a2837c8c63261c186855f0ef6117454983110c5a099c3188add062e1ecc2238ab28f67261c939830c8c630e943bd845d13d62a4c188867f0f1a2af43fe87b28abf25ac3bd83a508ba27ac55788210cb6206c781830d0ce60b2c31e92f70abe14543184a9392b20e943bd845d13d6261c18686730f1a29fc395c53b0e551ff63fe8986942714ec50949eb930e0c34339863d1cd214ec4f58a1386f24c9a4f5c45d0ef619cc40c49ad8b26162c59f49a18a122cc24c3c969061a4bf422e88950ef525fe4d68a80912b261c55b462d92fe18b422e830d0ef618f444a8a1515423bcc1888ad4912b1dec22e89ff112a0c445404895861a3e3422e877b074a19cc32d863d1de64c5444a8ad113422b624d6c311157d261e1888a78930729ec1888ab892ff19cc378489595560c4456f462d88ba0c343bd86730c7a18b45018b1d10332b0c1888a848c5b112c40c877b074a164c22e830d0ce618f4557878d104218b43ea8edd0cfe29ec37893131dd22a3a40cc6730de20e9422e900d10421dec18682cb0cb618f43c6844b0c5a4a142af479f808e3cc2305cabd044227f22aec60b0a1225aa1cfc39f0b2e157233ac9870f1a260a318cf2d12c9182e18b897a8abf137422c87b108fa0e7c23f8fcd201a206c781906701aa03c4393879f08a6164c318445d9d8619d455a8ae3074a1dec2af900d10462ef42f686a1061a153c33a864108ba19ec33e881888bb2b8c1d2877b0abe403440d8f0310421ee422e85ed0d4219d432d860b0a2e136422d8f9b202646244bf891d0b2e166444a87a88c172b8c1d2877b201a20843ea88230fc22ef418686750cb619044d6858b0d2e1344305928916164bcc4fa460b95324bcc29d89eb25f60ecc30549ad95c60e942af900d10462ef42f686a1061a153c33a864110332c2c58892f3103227d44d68af892ff20843ea87b90cfe136422d8f0f0d360c0482a455f9d8619d455a877b15c6157c1d285ed0a9e19d44bf8af9161a1424573903917b2206a504d2a50dcd25fe5de830d0cea18f44fa8a931619157e22e830d0ce619d431e8ec7174d117622e8ae30ef60e942c985ed061a19cc33a865b0c7a46244bf93090abd25fe571877b074a164c2f6844b0cb64624186845d0cea2dfc979897e8abf26243788f8c88bb196c33a83a50ef62b8c225859308ba403441188210fae1f843ea91691d3a113c504831716be472c73d445d88ba0e943bd855f15c5117657183a5201a196c33a8673074a1dec571844b0b260c3431e88210faa3a7422e8a0b14263cb630c932a8abf164c2fd83610142403441187d722d2157c1cd81b9257e108a763c6f126252ec67908f669737400c5d846098cfa0edc3048b9a88bb11744e34ec3861a4bf45de4a13942614dc5054e9d8cfa3b1a740c34b13a939ee33d860b8c1615aa5ecc6a726752f5e2e384388f1b19ec3c64a4382d6108a464c8c91d010c363bd830d09e713cc54342ad818e09fc15649d382e2490234fc31114e50c5e33a831715cd18c626e8aaf10421ec424187d510461f5c2f68edd0aba157c34f86310cfe0e7c0ff847f0e0200148a74317862e1dec539831115611d9e3398af4862f19cc18b8af488bb164c302829b0fe50c5e1868af7074a11744e98a430ece1454806881b1e060c5c8334add8c8218f429b918493a7274c521c37912c512c6258858707661cd24e9d31715d5117633a8ae6862f04bc823430d93a60c5c320909506190c5e22e83170ef619e41d2867309ba148458385ed0fc620843ea8a43160522ae1b888aa93a70c3418b85150ef62564099925312bd0c3618689d312d52a9656e813315490c364e9877b061a04cc53d4bc987423f5c7f690189743450c3b98e9c9737162c7e9430d862e146c55c92b9061a27e44e9c51b062d233e96588c99e9e3f5a186c45d062e0e94339851b11922abc18648c9903611c477e8a7a91570dcc537477788e23bf222ecae308ba19d44fa83a50cea4d8477e8a7688bb1dec33a845d026629da22ec675156a4ae44b34317862e1dec4e983a50cea403440d847126922c4a18bc77b13a60e942f68317082619e4165865b08ba22ac9a486c70c1a13743f188210faa1a6c34b85970b320c643bb845291570e949b089d288bb11743bd89d30cf20e942f683170826196c26e87e31736208440d90590f621ee43ea847109063b7434d86c70b2e1664182860d209623243d4445d8ef604cc4e986791ff6196c1d28bd90bda0c5c2098bd70cea190c26e87e31736208440d90590f621f54238836b09063b7436385970b3218343d488cf22fa2af422e88aa94233c0c7fe49d38ce61dec33a8b17074a13745cd8b488d9f4bdc73d87c6862f19cc18b8a8513a61dec1d28bd70cf21b3c5e4860d0c1e3cb2367c77b074a17b418b86790cb618f43678bd914e629fc5378fd720b2208c410881b06e21f5c23889e91d021b1c30b85870c1a3fe42be8a75078a29e24e9c77b062e) (ReplayFast.packedGroup 6 0x3cb405d4a939ff6327c6449063193207dc0238fc300662fc483b8a929ff7418c64c8c9f191200cc023904703ee3fec6318fc320be331c152826d180e012c13387230ab2155c8e9808500de018c035802d01a2152c0798cd108ea13ba152d04f1f860a9282fc1f7008e09ac82782a49ff7418c64c90471e763fec83b91bf20bd41de2ac82330472438463c50638066327c644907718f207d47e1804720c63c4c6315077842e411c2ac84eb039a42e4165823322162fc2831d0470e92327c6448c7902c62fc40b28cb9047a1e1a823cc9f208d417e0a88c4ca08f00cc6448047208e1bfc7e1c3d10aaa3f0c60a504f8aaa18842d18cd2a09305dc0d4504783f63fe4669503f808e07ec37f50299722333a58ec11b1639406632a863f15960bd48dd4ffd87a22f6460a4ffb82c62fc27fcc5550b453fd611e90ba9fbf07e418381e09faf04ec7704baf975e0a827e9c58b0b122d1a7dcc04b009e0a5a7b3ccb1060632427a7c5550ab2082c0f64f3d807615642ab808501c200b2796c18f01d93c462aa8559041e07b2777c717014d3ba603d87629d8f1c5c60c4ec39e22068a75cc07300ea0c9a757c45b0d1640fa56ecadd169539967328c649cfb0f9c65690f49cf70f8c1f08ce29cd3155c2828509075d399662c856918d5324e6498cf2996f490c656c50d07550bae2f68665248a4032091c12305d5327e2aa85592355324e649856919bd2d3e2798b4e9713176c32a8b88985b2b141b68a8697bb0fc45ecc2190b512a6e2ac8a9a97ab11d487f4bc98aaa086c7324bbfa3320eaa5decbed082e32e248bc91718592ed65f28c5b0472315a5d3c20f03d52e8e0ff820318e52e761cd849e972b32142b48cac972315542ab84b907952b7e24b8ade971348441a04b79a372317a5bac2d518f50b6e15d834905b52d7e03480610c8e194c32a864d0c7e057c0a88f7e963b05e40d44aef990232dc16a8c2c95c7191c32986550c9a18fc0bc81731efd2b7e1f6924295bb281414d89d495b3145c5994acf8c42327a565c55904962a6e10881cc953331ac3108c5a95272fc47e08c4c9523002c0794a1381c62dd2504c1c12302417a4f5c9f90536272a4efc6790a36198426e8a11232d0bae175831e934319748b349879ca610a46a349238c1a4232462c6130d1a4b6a460c3e90871158e01e91ec8a3b0fa445a84b9081300a41e342318a3e146c5da419f8a3a158c0cf8409118208c428f8bbe84630d7c0a285150a3e24ac496823088131024460c50b17b9133633d88c08813231420484cd12e123162908b02833f158c28e819f124623124c1c04d00a2133a4aec913122200b2491cb4b0a424c8c4c248c58a3a067c5a5851f1329230e3258eae833f14745a5856302921454461819f14b6147c4958e6f1189230e2b183750292257441686f90292145428f85211186244c4888231068a248a461c1491cde230c495892d068a08c24aec51f0a42257477e8a151cde283a4aecaa11cde2a5a491c1491245230e0a490e708c6230a491cf670a3e1484838892317122e8c23190e6924739bc5ca48c58a422442461c6b70d72413c33385f5251a277a2b1c51d15c2147c2908ad512c241dc568451d8a3a25c41bc8abe8a3b230c55f851d028a158a28ec8c50a3a2652462c9850a2a471420486491535230e28a8abf10530524958864b0cae282240fd1bd103d1ff646188c500ed1b26028922c8ac74c942ea9062848320b43bf882f0ed220c43ab87d70be2087c15d83470cda06f465a86c904820b6c2b183df040a3ae23d9c0590e061e8438d926307750e760e3839c8f1b0ffc97246bb857619a435d477b83821ab42ec840f25d1140e35692eb0a0502d620580b508851dde2a785ed1dde3d9a3b3c6350c4e18bc31b88288b5315542d446758eee206a319c6330cea18ac87446759db21894319467386de466a320c5e90d6915fe2c2857f07264a1a318c5e920e9182610a81cc845f0b1411783428abf0834863455d83820be417a8213204914b677982ae89071a0c8c94083810600b223ec13d1f7111765c68b90874b0704033803d0076019494d439d9d561614567857e861b465453f41c18cb60e943bd852d08ba19f422b84d5061a1a940e085ed201a4b5c411882110361f5c3d887b90faa3c0c1cf847d08fe1a6c34b92df073a035c2c58517062f12b478783bb060244ec08141c1838239a2186c4830aba1dec22e852d09aa07041d28673061a14242af8317179225722afc77b08ba14b426a8457074a19cc32d855f0ece248c2c58b428abf135433e85ed17921acc41087d50d2e162c577430d8a12157c3bd845d062207041d286730cea0c34298852d0ef619f422e83a50ce6494c55e878d11822b2a2afc77b08ba14b426a830d074a19cc3208509062e2f2458385310812140c0a288188abb07044b544b18cfa1a6c34b83010961120e1d2877b08ba14b426a84830cb62f2430481c10ab9120e32d83a50ef6117429684d50c1219cc5a48449134219cc18b8b78838307043bd845d0a5a0c341d282cb0cb618f42af86312316120c28b89828c63157c0e0852d08ba1dec1d282cb0cb6120c28b851d15f918b628b851d1521157e0e0877b0a5a117426a830d074a19cc32d863d0de21f943188b9d0abe2f1431685190c264cda318c44b160d18b65ce92f71789120e22b867d09aa))) (q (q (ReplayFast.packedGroup 6 0x13ac12b874b24ce30cc06f8ee101022ed48d58c5921760b2c24d8ebc84af095c623870f0aae126c8d883af17ca104c03e902a8f7b0d4c62b902918b2031c3aa825718d60f8c1008035009600fc2ac85570f7a2f94040802d01a2037c6198bcf06160c1c6308c5d050644aa3decc59008e311c63583e318ae080401a855700fa1bfc79d922109360eba3aacc6b07c630443aa8be50f7a0d4c62b902918b2011c6358201006a00fc2ab86ff1e761c8c42a8c47240624c48814855a0523164063804b0ab2155c0428a13005a30cc0688bcf06162a4c63047bd8eaa2f946088c6b07c60d4c62b8201006a012c01f85db0b922a645da825f10aa1ef45098c330aae3eb45dd893188ea104c1d747bd90aa2f947e08c468f5b228463347558eaa012c2ab8559007e020401680d1182231ac1f1835318ae080420f83af08ea1c123aac6530aae18fc024804518ca30cc1f390f517222efa275cc5d18d61a54275435398d60d4c62e820707c615642ab88a118ce1a54275901921722a6c24d8be504660ebc87a841318ca01245dd44eb95322d1a1a9cc6b07c615642ab821309d6469c0e682cb05d230440198755083e42e41d783ab18b611d41f38353040a31940248faa8eab00cc11983e30bb617245f28261221640fc7fd8c588e2b1564119860917691a1e02586530caa06a4343817701d912962aa8a6b14c50ece2ab8cb681af020c06b83b301061c549218555084a15cc21584a500e601bc03080a502be020c01f86470ca61954326863f03521a1c0bd81631efd1c560418555084a15cc21584a5014a155c286816307562d7c0378073244d1a1e34381a88767155421285730852319206bc08301ae0ecc632855707ce0eac87a85551d0e15cc05285d10bb210fc25f8c33083e104c23a8be52466126c387875518211a1e09c8fd68767020c4ee815f02c602941758c2319ba17642e8843d008600fc2ab8bf300f60ecc1d5806100ea0fb40a881651ef2313c5c480d1075e11d4287910312621c9c119871101250ece1f185d90ba2029421e87bc85d7155c73e40d987ae1c0a06bc08307aa26d44ee80d70aae490c1d78413083e2f9403d80950e161c547a087ad015a114c133911b1531035e4da80830bb20ecc2e880a5087a27742aa85590aae14341d5807501ae03645c940d78aae020c2ec83b30ba2029421e89b50a1a0eac03a849b1822143c23a88a113ba31ac6338bdf008615542ac80d7173203660f68e6481af00cc1ea8665201a0bac410820123aa016400880d901ae1e841dd868723fd27762ab89c187de32b48ee49b5810617641d985d1014a10f41ea8043007e176c32a85c90ab2155c0b188a102a205940af808f06821ef41d783ab0a1e0184039807507de2d7c01680d1126208cc1308ec902f6215c03d809321f2475a498c4750caa15542ac81cd21c624c44da8c7b23aa07b453649b5936a32f4660820123a924c65f18c1b182608f449889dd069227023dec0a502a205940af88a10aae104c286851124864774039807516be1ef451390f117c51ef620985db0f7a3b240bd90f110ad289e01980430ab207345138c4917da330463b807f012a08047a24a278c7e195417c85db068224c416b90f117cd26d616b8931944e29541a589b490eb2b3c679485797ea15145fb4777969e191c32985550ae6133c5c68b86894b10a466d449989321ddc25284a718751dde66c84ab18790a9608d90868547194c2ab863f07de2efc8ee426fa1f2024a083c6470ca6013402884ca8107020c60f815502be31340838c6284d31cb47a641078106307c0b4816719722fc4083925b237d095e0258f3c820f08cc11e823b18f22a6c64c4083820e020a0dfc2711831041e1528cab01de080c0ff8c99203231e2041c0831872034c0df8bf104ae041c0784257854a32ac2ac82cb05aa0b4c63c8cb904ae07420dfc0831872034c02282a5195603bc0198be10ab2041c07882cb05aa0b4c63c901905f624c40e88c991912334c60a823301f20c1c3108bbb154e0a8c555841504de09a43bb410781a601141528cab006615542ab87210e4e1cb475b83d1182a0f5466783cb0942041c1838f111911020e1528cab0066013466888750e4e331c60380430dfe1d2442b8c7905aa410c0788c4d01a2003c0df808317e208f479640838ab2155c01c808290af33441528cc7180e21d439380ef0caa18fc42b82cb05ea03c406a81591899215e15280ef2032326402180330ab20bec49881d11912334c1198856998f21d43938cd1009a0a9465580330ab2331c63c803d1426313406a80f105960b4c17d893103a232e46448cd30466095c81f8bf11e7646fa663c8750e4e331c64c8cd1009a0a94655803305aa410c0788c4d000a003c50986ff00721d245f88239037d331e02682a5195603bc80c8c7905aa410c0788c4d01a2331c509502984163fee13f8ef090eb00cc6688eb7008e32241528cab1ff60bec63c82d510e93fee07786550aaa18fc74682f699a30f441f083d5205233427e1c7450eea1d0c3a48723006607fc16a925901e20c7418c8005001e036406b867f0cc21c0c0df81c30e0e17c43e8839e9e5b056465c4cc780ca060c0874a938506474a152c0ef0066194c32a85590aae3f0c64f8c89008e418c64c81f720be331c152826704da301c0258ffb152600e40618081005a) (ReplayFast.packedGroup 6 0x20c4417882d0fae1f54775874f08aa23342c3858b0ac2127c45084ec8ac319c447344f9918e165c1fb88d3108e197c00b8679007600fc32188f90b32161c45684f90d2e1a642688561093e070433888a28ac3005c230889889f3005c28d88470cf2234c3618065007600fc0348813101a202c40a87d71dd6284437d8cb509f211540978885093e1344276854d0342158453248ad9f363eec74e459991f2231c00b88d3108e146c2cb865f0cf2153c351802f120e1d3c50887c10f8a202c3dc880110663c5c46b88ad09b23c3c8698e9d0d36247418483d50b32221c15d8700920f005c423867911a6115422d88ad120e242c78b88d6921720c441787d70faa2332483c84711a6162c46b48f9918e005c46988470a36165c33c86cb106220bc41687d70faa3bac3a78f9b08aa23342c3858b115a235a466c65f007600fc65a869709a2127c442c1c10ce22212456c01720f6226645681331131190e466822b002e146c1fb88d3108e197c33c8065007600fc034882f105a1f54775874f09f2115409783430c86127c26884ed0d2e161c2c588a0919b231c2cb80170a36234c423865f0cf2019401d803f00d23c5c46b88cd0c86195c15f849f09a213b483d85870d2e204c3eb8cb510e523367d7835f11cd231e227859710a624c44a34597802e146c46988470cbe19e403380691dda3d5c76d91631e2e24442d68596914341ec46b48478a1a23e42278b46908b146c9a4465b8a42248a31ec5210c1a464a2cbc92b20f62cfa18bc9350b2624ca00bc01711da0c5c2cb9309107d165e032803b007e01a431e88a0862f0c5c48a844b168d0c5e28788e70a0a165c32e8649062d165e2cb8065007600fc034849f09da4bcc42384470a1a21122cbc5050a1e239c31e865b107e4bcc97a8515062e24bc48a893d1272116c4c94317907e4bd428a92f3062e2434225893a862f1a842a7900d1042206c3dc87d51e06231c483890b09b219f422d8e9d21a61fc4257869b1002165c2c5838d01ba0c5a463c5ed118e46444664a638bd245b252ac5e90d712286324868f09da127a343c4172465005e46f8017067e2294188888a8cf719ec2c68edc802f005c19fc06900ca019c03187fc851f0d744504017802e0d7c47681590de2427200bc8ed06ee4284115833b067e3c1c32581450a2a005c44588cd10e61a1c46f4017802e228447340178c36018c00b806700d20ad42d68293051e31c42be81ec929b19748c448a39146221418a894c944f01ec1378fc69427088c15a49b589ba459a4a2c3a11ccd24c61b388a1844617e48e34857809e012c2f085d5052d215685f85ac8f7b0e2402c91e50f4211d488383b88f5b0cb409a41dd87ce07723bbd0412209051e0a382c70edd1d5613f82b28e2b00c40218eb68e13456c87d9042854309b415046898d121c22343c315207513ae00683a281073cec3918a910129002e04188a1001512968818499a126480a1a9c3d51d6d0a8e1ec8eb68017020c4ee84990016129467181fb193e3232040ce73054d00460638a92801712940418e7b0102155467084eb17ea002c74390f5097e11d424d8c3d227e3e62005c499062613ac1a984a517ea020c73d82a319b20044209800b24861a1c24e8c508017020c040847509363e6437f8f3b012a002c38246879cf612942758bf509320c4c1a982a319b2004420980810ab201d437f8f3b013208cc0e68c7b047a05648dc40118102020c6708557075e0eac23a849b00e63e6437f8059227e1c4c79d87a10e0a30f44a5800b002246bc04a84a1088e47fa275c0810106126473d85572362107c7cc83af075611d41f382a30e26055c4a5449da4721bfa1a9c033006a00c41a98be28547327c151449981061a1c24d847509d612640408e7b093a152c6128bf502ae1c1406a8c50893b020c2ab86870a1a0eac1f3808100921272389c0d50e091a1e04184990102155c1d7841f175113ae2ed85c90aaa15640f984eb040a081c10081fb192a31d464281cd15963aa2275c1f30aaa156465881f903da324224cc081010639ec2aa8ce1228e12647cc84a5195e081c2758cd91d0e43d425f8475227e30f2275c2070062020c2ac8049223a1bfc387872309d611d407980f724b2002c1658c7b246e024a275c0310dfe1c8c2ac855724860ebc03a8413012a2eec005823301e207345ba44a58a96020224cc0810062020c2ab849b075e43d42098155129601f404a870f0932447424ec54b19b1126610387128767086c78a435397ce469c5f542a38092011c645425799c62eac66e40d78d7e1bc2040c0810106228406b825702a2058c0af8e69076601cc03a83e705450bae2aa8a63094a3f4c2c98a68854739ec062804b007e191c2e885db0ab2155c34381a9005a05f40bb817f01663dbc4a286e709323bc43bb8c8f10ae30fc6758cc9184e07ec18580311f41035e04080d7010600fc32385d10bb2176c32a815102c6059473483b305d62ffc0478c0306820184037807316be302421e8ee1035205e40bd810d180a302c373832d171a109c566425793ba020a040c0d70106300404083ef17b22f2404180d71802095c04083ef0aaa169c107821518b2315c24e87ad008e304401984d107c20a8c38a8f3084af155c040849b23b90206635835318ae080401a804b007e15542ac83e30eaa2b7c63387bd18b6)) (q (ReplayFast.packedGroup 6 0xdbc4f74923a40a105c89b492181b604da48cc14511992456578829b13e12446483851b1fed2436483851b2641242e0bd9294920f146c41986cb10661a1428d86cd150123fe10492d484df47e403d826e8aeb15d474648fb860e21f2479c66711e63fb49b148f9806200d401b8df324de346a47acfbf1d4a0b1c44e40a7814e350a479c459090123b61828ba091cf2ac41a48a2c91bf036c09a48db860e42aa3c3c21321851d363c382d70e9a1c9c01d4017802e484246bc01715c5234e00b8b888ef7005c3bd48cf802e41ba364c0170d91233600b8fd8918f005c5e948c3802e4d9245ec01714b522de00b934c9167005c79343c3802e0f0a458c017233922be00b924a915b005c92848a9802e4022237c01708dd229e00b90a6914b005c82b446b802e11aa1cbc017072d228e00b8f7c9143005c7bf489f802e3ce23fdc0170ff5227600b8efa8803005c200489b802e3bfa44cc0171dc1224e00b8ea09123005c74b402d802e00b203bc01700ed222e68c82391be1023604684108feb1aac99647bf802e402432b87f5067604bc1b587be910f186c30981ea910b01241a94643824e190a43ec0db129d036602480d890f30afc50446bb86921aea3cfc657118516d601a879e846b16d411a48738a36420a438c6671ec517de33385f6909b199442643d980920f6205ac539016921b6357901a85b719a416d457f8baa15fa360c5ef0d811ed632e87b490b7147c800440b81aa0ca2032c40b00c920a61bc882890b30704811485383824052428c1c122c10bce0e082f285f3070417c42f583820bd2426c6a125ad211e3529054907f1a448c248058cd2201241bc5d924f1207601b91e48f27146c73140f1802e0fc410c8f388077034c078400d882e1e4c38780950006003401d481583820bea409c0d309560ee47a147fd92ea257c1a589508fef005c9468355038203f40a18e79038e3bfa33ac6751f251fbe2e385cd08790a860fb8fb105411f3e4548893026623ea3acc05d00b606a23abca9f1daa429235ac1ad0e111a6621b84310bc50bde0e082f68ce312dc81a46439d3606a2320c64109ba134c4cb4641931213644c64633847646fa1ecc3d900d11276018849c892f3f0c0d143b98e3a1e74054800d077111e61ed80370dfd049624b812526350f7602484d324450e961db90d2821b02e430e83751f9d02d600b861d0d220f142c287ef016a079c77d846b021a133a1d1c65d0cd2207218bc3db07c6393216ec3dd074501a601a909e80cf070416182f880cb08b405b808e807f005c0268f4a807b0c14153403b806e105c1ed8fd48073171c2eb8262802f00fc01c801710b2229401d806500ce0c9a01dc88b062e234c01d803d05e20d145d8876c80c71db47908e60807f0e9401cc2dd11ce01a445b803910a2005c42c887311b61d644694039802e018c03382b3007200f401f85fb08f2097a2f0c4291ca9165e6a48e4b04e6383a034c069088e22f223cc5e108450ac6334936280d301a4476883f05ba239c29e847911b6186443985e90562005c436889f0b2e22ca158c8730cd21a8400b82b106f24c3441486770d1a24bc49c894310da227c22d85510572077c3ff893d0fba3b9223cc317002e216446d847905320a6c2f488730cc600e401e885104b60d1435a88d31042164c3ea8b8f111516662f4859786da41d223cc873002e236c42c888b11be1fdc469433f9c32344411e8dea851f0fe476692f680d30b74473833f08f20a3c032806300ce01a43fe88db0c06199c807888a88f7199c9ad428f802e0a3c23d881b08e2143442d8efd112111ee147900d0a1a23ca1cfc683073d11e61b9888a88ef0d2c319439f8a3e1b1a19fc01710b10c967848ed526c50c5e47382dd8a2222dc147c44f11b500be0228fac802f0cfc16e828f0b2e17d400b88df0cba19e4133802f062e20dc19288870696426441188210fae1d5c3ea839f08ee227430185930d322f0c3f94477873e1f5410f86790d460aec7b8847721ed0c9618b82dd0b2e0a3c46f83a510e239b441187d7196a164c44e4317802e237c0998599051e237c00b867905ba153c351859710e639b41a6831505724c3a16ec597002e0a3c46f865d0cf20c5c3518065007e019c32088210faa190c1928921113621f418a834d0d361da418a82b908f20b7423d8ca88c87237c18b83a51242226c18888ae8c830a3c2cb85f511be197435a834524f60a3c2cb8e6d10e5165e42888db0446005c14788df0cba00e401e86030bd2165c12f91c705320d1432088230fce188c2c988d28b2f0cfc14788df0bf6234c46788b6851f239c1478511116d0a3e47388d311be0cfc1d0806700ca0c9c031888b06220a3c11982b50b2e0c544398599874a22922cbc039007a00fc6f68d1304723842147c017074200e401e8311051e180c3e788510532088c2fc825e851f22c41478852867f0c5c19f44f987ee1d8218bc50d062e211c4698017112204cc45383a510f2143c47f85ed0cbe1acc41087d5233e23d218bc50f09f2165c46988470b32164c18b8db11099166646988470b2e166422389188b33164c00b9039103611c432d89108b2f005c361806700d216b43778039007e158669184171ca10e9615f83a489f313e42cb84470a1e246227cc597002e146c46988470cf2019401d803f00d2231c27c836b0d96) (ReplayFast.packedGroup 6 0x1dc62a8c4503e601144ce816317f900fe01f8a17263100fe50b815f007e132401f816314123b2450d44c982c60d142ef85cb21be098435786a90ff900fe2648a090c9e19144c1817702c6069c01f8077204a0d1432882f51436436c119911b04ce303c5138bfc807f0d1432885df0b9600fc17a8a1b2242436a01fc3450ca2084c01f82f921b5132650583450c8a193c26784c907d2260c32885df0b961abc354815f02c628641308a1b21b60be410988cf0ff9286e1a285df0b96098432882f521b528660b1815f14160d14322864f099e13241f489830ca2177c2e587fb113e084417a826321b5285e35586a90dd9282e3278645099e12840af816302ca054460e8c3717de312c069807d020a1cbc79d8723240a480c8818cbb082611d49034a098c9e191408d81290991279e28c85211665277e637854919e126761ed921692470f6c491499980fa248e1c48922932f17242ec8422932710a4915871f2461264637b87031e821c3c8fc844701290b9e0e082e70cb1263602480471b8526264c4898d040a07dc6ff498d931237e40fd8e12931307e410382031bf5261e70081f71c29256e0fd82071b8125566e281f91ba5253e1ed807b12450d3e169834e8f67010c21483d50f65251e182803d23fa0c624a1c45913bd1e7e163879e927b256c1b9895492231164488491d97022a345c1934f1415229e5a3844f08962d6219dc6150d5e0cec453864b25b51fe63fc8dba90270f5440948fd889e270a472d0d10125204e2168812918f34dc2148e1e917b261c21584271a85222e0ff82031bd50cfe19f8f891115189e4959274843b17d410e86a107f2184431387ed0f86208c7a8862920a1189e31a8627231922a60ef87b490f7116c7d9901288ef087c23b484d8c06087c1a59178906717642e8843c877710a4915871f077520c6927916e850306bc140804f07de3aac121840123cd044607181108dd704a427342c98c3a1baa011c023059120260da81ec8ff315246d347f7832e066c05c853e8fbf02bc46347c9818e01da3dfcd691ab2354c6b188fb1a9d1eae6ea854b1c651ea63018a5285930084164479b8f9215323bdc2b90d0a49d2383c04f041e01da375c0b91f691b2e3358e77255d1b1e11e855b13991a765648697889e112c56346259b5a18846de4241848242922ffc5ff133a145c4cc45ff8a3e146c4c845cf8b9e171c7dc45f3860e3e7a22ecb8d08b916de24793008b2301d403884e688bb2e1c22e44198cd20d2420c456d858207322b5c40d0ef513e629988bc89eb162465a44a38cfa1f7c3ea906b0ad6128c34b43318cc20cc2256c3150cfe1a6a245c4590fb215141d08f951d95115620b8d08871b105c6814309842a086c17b40dd89160e3418480dd08aa2a1c56282bd109a2cf21c6c0dd0a1e0e345a8447d8be645ac7cd438d81ba23c41c680dd0cae143428288a916662bdc7cd87c5104a25dc09e847d1f7e2394520448b8a1e03745a8430986120e3623080dd164d0c2606e850f16a2037428685051666145c7c78af681bb11842868505061212b406e838d0d06291c27a8a5c871b03742568505146a118418484ad01ba146c2459163071a297a245c4551422206c286887b149a17a435c83450f7e239a1c6c3090a3612b406e865709f2458c76d860f0d960dac4f3905b14563c2c51140dd86120374282850f1796118432b84550a1a19a4245838d176e2da428f85f31f264164410881b06d611c436385b70c1e200450c82bb20b62b6a256c30908c211542868505095a1894342868315123e4c40d8f030e9e2a7227ac51b1f1d12b61848505095a2cb422a87930cca146c28684f515e23b6c46a8a7d0fee3c2c55f44f588aa146c508881b0c922bc42f98edb0d721b1c78b83450bfe13d455f87bf25b6236227acf0b069626f2256c30908aa143425691630f26199457644ad8a1a14143b5448b8c4a1a0c5db838d8a36398c7718f8f16c10c26282850f08c214341c6830915e90e3628f851b17710c26282850f08aa0c243e2874f16610c26230850f10662c9434186cb0d8e3c5c2ff850f16860dac32486570a1e4b6c79a88a920a50376282850f01ba143422a865708c20c2428f8679090a1224245847509ea20c4417882d10661f843dc87d51dd61bec26c854d095a12bc48e870707aa0e3437587f91eaa23f42b687a90b22202434e456d8ada163447d869c8e0f404c744438d8cf2136425684af07aa0e34375cb6b089e2f121c6c7f1071a0eec3cd86eb0e4644446bd44f58cf2147c36386cb0c1e0dac27a8a1b20b62a9227ac6790a3e1b1c2dd8f1709b214a450884f50f921f042a687b921a612bc1ea81a30e821d0c3cc8723077644441c48d7286132ee45b1874f0f8a20cc483893306d6183c50b905b15ae04cc55140dd8a0a143c5e58461127a2c6c286850501ba197441686f91f264d8c5b340dd8cba19e424284890916115423a851f01ba1b1c40d90c481bb1eac32e867909b2147c48e84af095a1b1c36585af0b6e0f54359870710420c2406e87d521fe040c74e869b1ae61ccc1038b7a927b197433c84550f2524ee11c91be8eef01f409a403f842e084c12d4005841600fc74583bd24d5000e00280030eed24e60698328926b031463849338cf2146c3634931889627ca497c69b20221a5a495c5bb0b6e4d0a455c8ab13d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca407e800f1412143c75185050a1a41144ee927f05e20d840b5816502b2042c2fe82f70582192c15b8651249a186c27d86e106d60a2c14c822d00ca177c2f1854103a6483c1f984cb02020d147b989510bd6187c34b821f065e1e0c3c287ed0b8a1d9c7978a84821717f47b987290216185c2d1410ba4fe0bdc32883ef02160a2e2d1812d8c960fbc96d88ad071e3f842c2410b853208b403285df05160a4c06783810e0e04b4085819308ba38d46f18d7f1bea33b424b408b8116226a23ec7651386272c23e89c88ecb0a6c48a89f908fa27da3b1c8850e4d1ca647e844f12291ba68a5831c8c67258c4ba896908fa25aa2efc22d1f0a0a421dec00f01fa0bc4286850f0372161c374423991fa0a6c48a844913e5003e14c80fd08ea003c2ef8a090c4a0ef431082cb1a46360406a80f50e4e1c448df8633047237dc1748e428dd3113c57a900715d90ef60b183bc8bbf05441de458388a200bc14f88fc88cf202474682f887cb113c04c43bd8c42143c3788e9501fa0b2c23a81171b010d460c590cc863301ec47242e58e2e02a2151c2250136226a150cd81099e3692007c621001d09c62ad8239139906fe02482a2830b038c089406387ca470a02bc57d1d76160a007c00f00ae374c23a80fd1ace0b2c08b405780c6015c1b2800f01fa0b2c0c286f11bc9061613880d32411018e02b8365001e0b2c23a806301ee1c8c3a186f103463792031c00f00ae3a8c07e82cb1a9a355c03181bf1ac205646a8826d030a35ba138c6f11b01061607e8185185207041c082711af212143fa903484e3151c6be86d91b0109b6761878880c703f4101836106ca0d1416582e51abe05646a8850d02d6340449d807d04721c3c3b18835137e26f44e1877500c60c720dfc0fd00ae0bdc1b08eaa830b063c0c28d2480af003c07e82cb08ea015c6e98d67022f47d407b4057801e03f416584750406015c08b81bf04da35846ab88fb1aa106fe10180fd059611d40ab81bf04db174c88883070e4647cc6e241bf808a080c6b08d01060e00c42288700822f015c07e8475022e143c3788203053218947c180471b021144389418584da3b1a08bc057001e0b2c23a811701ee1c8c3a1850f0de2068c74a411790a23a8c07e8d611a9a35ac02381171d6614146bc815702963404042803104760f841508d24822f358414c8185030635bc135846680af003c07e82f1059644342878057022e1bc406992091d29045e13380fd0596355c08b8157037e35441448ec71a49045e6b582670406340411d8bae80af409c07e82f11d76192c746820904060b044288ea3059611d402b85d301ee1ca43bc831d0afa143c282850d034e1bc437091c12006369425f8116834f19fc5c284f315862ae48b18ab080af3aec3258e8d0afa195c07e8d4d116a411428681dc801f003c02b816501fa359c0278475204e0bc4714864b1d763a340d381630afa364c68a823b11ca01e403d807d115a34e46d783c113a5015e0b28057001e03f41788e8d02c609c423a80fd221a099c0b182890632080c14c81510a1e1bc43128d2322221c9c388802f089a480a18cc2031ad63404692823b1dd109c610180fd059611d40a881bf22221c8439487390ef2143c2e9831d26660c620dfcd6f1aa2036c4764057801e06fc0b28475038203f47518271059603dc39387650066080c17881a7221a365c13382891a52010c75b805702c6341a138cc291856177c6a641bf8406003c0df8475059603dc394878b0ef2174c18e816504e10c665c286e91a4636f403e92d084e303f416582f1034e3a346cb827114123c92138cb8506a21ac43748da4837f03f46a68d6f13be349413881a706c205846808a2704723aac6af41a78236013c42882f1021e044c1048e8d221a069c8b983bd00ed003e0078a091c6d003e0df800f01a60a644c482cb229e0c1c5048e0e801f03f46b081bf0532262416587fd1ade0c1c16583190ee61d443968ea301fa040c00780db03c23544133817306f91ff618383190ee61d441358fdf001e23b20dfcea301fa06fc6b38d4d023603f46b08c2b18520a644ef8d2504da119c6b78179022a043c494838088cf0dac181828d13d106fe2338ea305320b2c23a81bf1b2637fc3fe826b06d6277c69c828d13de2d940b78daf01aa306488a80f493bf046c0629048918322ac50241bf88ce0b2c23a80f70e423d0446081bf13be3694504c50f0de1277e14c89df02361aac7028ccb141205dc0b78d3f24aa36d20dfc6ab1ece0c0c6c6811b037e282608a810f12531a3c161907e837f05dc0b78d33037e36aa460cea314120c0c4608929070128263778e0e88cf0a644c48ea3059611d423385d30ff9277e0bc811b13be043c1b2885093bf1aac0e0811b02f20454087868f0de221d4073492982f21bbc6d248c18dde392a3fec1c1196232cc7168d930bbf046c0bc8381022a043c34780e688cf0a644c482cb08ea0dac2e98d931bfe09ac08d8cb113d20a340bb84671c6d174e8a680f688cf070408781150586119c3fa86ee899f13b427784a108ea4402264c3e90972047c276403f807e285c4ef41a5895224a201fca17007e132467886ad0d5617742e985450bfe117467481a51182139a264c03f0d5a1aac2ee85d319e215142ff845d19d210e421f88c10252124c2478051018a05c40bb8cd71842) (q (ReplayFast.packedGroup 6 0x85c065823324de3b3c055832703ba01cc08e84cb1fe2479c2339261039209b629f845d2271022e329824f038e022a111c22904460732123c16b24de0be2055c6550d56032c767809b048e095430d85e30722479c03088ac80af03f402b850d02ca409c32b800d208a192c17885df019a058c282850f059611d486a82b3049e099c0ee86f124fe3fc430f846704da12640558d031a4e35dc6c08d630062160a24cc6550ca2012c8de88af16e502ae1778063806646ca02bc0fd093200341658a090156177c81382f102da195c822927f0b2a0bbc02b8d7b1ad2340c6c0803100c5165632a86510096031c94b80850566093c45683912379018e103806280af282400682ef08ea0b2c07e84990156409c3258657208a0bc493f80f70e4e1c4401985df0a1a169c75b81dd00ae09b623383e51c1e07e471b40ab801a282407e8499059611d41b08159055e02ac94b82ad050607cc10c85951ab235a46b1826d1ae116562ca844f08a2152c8a48d1e8b2b00cc6e38da71bbe011c7d540ab815635642ca8d2681570abc13382cb08ea1a1c07b87211e8202aa2d3c3e1089a35149198d1e8157112c2a580ab1a8916562d3854b19fd12660b5926f05e112560428189029500be0fd802e81eb35646c38dc70dbe3762053c24f0bf9028e4ad8954801b003405180a704364092053c4950a1e1bc4006815102c6123c00780fd059611d46b28d110c4a035407a87270e221e540534495814600340b280fd0bbe4092051c00d02a2058c0b2848f001e03f40518a0903a7386470a8e1d1aca34446d6840b082e1262051c00d02ca409c32580fd019a177c15980a307e2074c07840a3891e143c006816501fa409c32585df0de2033415981291d92493447c82b504662144751815102c6143428282cb02520334364861f08ea028c6a98d031aea26646bb40a382520334364861f08ea028c2708113092a05fc0be80b908ba1a746dd8e41065a392224ac2ef053203dc39387111d6e081c1d340a38252227c267804d1206367422a87ce801b11d407e800f001a445c28786f10146359416580f70e4600cc24a8e270adb15b46fe44958256083419343e58b3a16542c78bcc874f348c5338e50814703f405183610bbe4834006424d9a9230646de41c99ab236fc6e38dd70e9a361a006c0a306c203f417881c9092a0032085ca67012601ec6a040539a5e343403d810a801b123c286800f01fa0b2c23a800d1412359407b8e271c2a38743938207245e113c45c400d81460d8407e82f1091e08cc28782cb08ea0934378800d01ee1c9c38883e501ee1c8c2e28d171a460e9c02985930dd113ae02587c8814f389c70e83e3082e13ac90240a3814e143c37880a2822f36b4688921d1c39028e00780fd059611d46b281171b99005600a80a2873b481470e40a7873a029c86082b48adb0f8c81f439d814e03f41ce90270ada0bc21d3c0f70e4e1e5468d83db089e0e9a343cd0d079234ba2e9d24d0c3643aa2e2cd171a36348c10384788b4f112c22790f0879303dc39087271e821c442e990f2873b029c28780fd02b24a5c06582af04ce123c378839d1aa6340c6938d75183243e490e439d8de2099c165847501ee1c843938f410e220e7460c8d41243a33da1cecd0b1a5a1a1c6db400d9ad236046ba8d03040e0f7c006438d9d4e1cd2053c2af04ce1694247850d0a1e03f4165847500ea017c0f982190bbe085c108820b073a05ac0ac86510caa0b0c2fe8a0909da4dc405391bd115e0f2430f85a71a06358c6a98d75008e0e3424e45a78c3e1714227914886fb376c4c6899d1b4d029e6ae81f305de029c6818d811a4e35d41ef807b1321029e0f985a7116a029c2e2807d06f91b7e18590fe8c3f0f8c1ea8e548be734dc8788d108bbf084410b82f08ba71124919437d9b5236e41be8dbc8b8b348c687837d1a39169e038807509da128417781f30542169c6a78d531a0635a46b180db07c600c42f945a783e601c403a84cf1b0a0f8c38945838ad21eca24bc44f089625e2053c03301ee1c843938f41110a029a23ecd851a5648ac6cf43c3899e361a061c04b018601da1dec8a70b26263a1cec211042e0bda1c7c61b249a1b7c37090eb0a8209f48f087ee86fb03dc1ec8726861325cc2c9896c858335946c88d1111ca01ec69b410b9a1a35644728d86801f042c007821b10a9069e1e183988217042c24283bd02ca0ef4504850f06c2069c1a2800f02160fc475180fd0a1a0c24160837d1e4a168a184c34505820c2432587e504710c260e083091d2616aa160c2cb08ea0b021c0c91513850c6614d8a0085833e0456e837f11560c647178d710cba080c93b85d2834f069c1de8361001e042c50480fd059611d416082c31d6614340b58159092a083c4a8829f0f7e11442c1844f22923422160c00f021603f416041a7877a0d84007810b1d46282428780fd0a0a1434160864b249a0c645a781a70cf22a1453d916314e50c665a78b4d13a22b044268a8285830fc418485ac83a7074c2d3412d8b46185c09642999ad2365468b83191a750a2e7278e531a8e34841c4894e83a7185c96d410b801e28242828ea30a1e03f4085865708c20bdc813834506c2143406e816b02b2074c23e8f8083a71184324924d0c3613ec2a080650b461924462839d1135042e00780fd0a1a411493f82f106c2) (ReplayFast.packedGroup 6 0x38dc169849e80471414011850f0a2a03b2011c0230a1e003429e826d0b323c9489a8599212e00ba096c697140e0c5c402839081db09244b9408f92fa16344bd40238046124c27240539a221884691402389ca143c01184e50b32014c04785050d2618642c982950d560b848d682531e7e191c15a408f80a6008c272848f02d609540538593052a166417084cb011e08cc133838d023a0e9c87c824c814f018402e84ec80a7008c29e816504aa014c0ca85991e4a13442ff40538b260b842658253048a186c1bd8297014e065c0f6811f24d1008e272850f0b32164c27284850922003428281650046014c2a08619086a04b489a80ec825b3c943468e930b0a0ccc144918310fd03b623a80aa80a7139423a8599032a3c9489a80aa80471394282802300a502ae312865107921a62029c3450c65008e272800d0b32123c011811f2416189408f85992416132427284750b263b1417783e501561b82011c53d02ca05ac2728505001a16642c986e9090a124423a86ab032e1b6c36e83790cb204b41b48ec5004647c411984110582014c0768326856b10c440f424992d225ac4ba8f9112c503b61248fee811f1aac15a82b304a6091430d808f206a03b42f146e98aaa44f443a46e184861c4c34ccd650c423602349c5050a811a1e22789628caf113c32246519d2a3732231c46315a5193e2a78665201a1a947574649880a023a322c44b15c917fe453844f08962d5c4d08b5a8bbf206458b40ed8caa194c07645d3915a0bd2186c30d1621173600585c58af630322d6c27d0565169e1f692a8830b047c0c24599941213922cad25b0125032e1298f5e8157032c0558de70402384a1c6cfe50719164e03a91328b13086427543f582560fd22c1c883106516061b684988af317242ed82628aaf173481b44fb8b8e4ce21e6c5930b1a2db2053cfe5014d09661f483cc8493092412c44cba122446c27640a78d564a4439a80a70af10c6618c89d0898f0d344e1449f893e113c527449f893e113c528449f889e26845254499889e29ca244c44b117d119e7a4839088cb173496c445d889628ba21fc9f305362712203cac116822a0c500836d0ee10fd65d684ec87df00cc7894399805a226c1cc43e5823e13b403a9269039d0f260d18eb522050e462278af484db0dec1bc826d140d0e3e12582ae86a300cc01b803119f90c9e17881a30e8e0c9c1a8820303fa36221a8c2f1110a113c6c18d4b094a3412193c1a30e861c8c022911107ea080c0fe8d5a862f112c3c0425587e216b47f1807104a9047608e8b7716710b862d282e085f7164c4f140c1818e13ac15480bb0182009404483cb22b9032e05580ca85e300cc01a803119f50ba601292bc85c30a5478e84ec85470ce432c428b92a60a6c4a8427988760fa4084425b8016096c5f48c9719361b1c639426d84da112453a8b07145e1664559426d93e22bd45398ab10b3228b20e4c1c9134616344cf425587d23dda123c3ff0879090e1ea8316844b0c1443e41c98b26269a0dac07f05c903b60768898825b155c7ae411d8b263a62088c1b50059042630c843f0876101c1e54065808a019207bc61b1f6903d6134810481bb04240d140ab840a07f410180aa8197032c17d8988819707fc1038de88157262417d8dee814f0e4c1e3408b8046052a039ca390b1228da032c049008e362a007c04f041601da001c4750596003c00180fd141201940a881631aca34446d680f70e4e1c44227920280cf1c5c8fc4065801e000c0068a091c46018e2a58dcc80af152c2a48e208073152489c402f8d3a0ef46de8e4b065a390a001c057042e409402b8217001a143428280fd141200e402580c7252e0acc1b0827f05060894850806502da021444d9045042e031c159828704fe3dd40ee85810736002c94b82250096021444d828304f608cc0e082cb08ea019c171824f000619141218391011a479c44e869901720f4407186e5098e17fc6bf8da31c1a00bc72d40038cb22ff46178cf50c3e000c0314067844a012c042889b08ea0be403392bf0c96430c1a886e1099610e422e913901e9019613f804b0a1a141407e824704aa0a8c24c90448073015c10b80730072446c2d6403980e600e40558a0900ae085c006850d0a0a143c07e81c1059611d4133811d0196127c324865308c20374779924d09f63cfc2a0827d04f2019417480a70ba605b2032c0fd05f206dc1b08159056a019402d889a80e702ac5048057042e003428280fd038211d409682e902da01cc24f864f0c92194c232846101ba072415782b3223608cc0e3805b1136022c09d88870c320444889854100a6152414541c99de6493430d883704864b0a031c3e500c501ce03990912556015a039c057042e430c133839b0016122405580fd00ae04b401c8a090a1a07041658475023a19641658267023a0bbc1cd800b042e4b0c193823300e607748f3861f0486186c30b8693094207246818a271a4d072603184c507ca3692096c03900ae03f417c8361258504766178bfd0792303a01cc0ab1412015c006850d0a0a03f423a86510c96195432b82e1057e0b8c822816d0072032e1f782170b5900e610b81c125860c9c1198039257e04748f1909100a6178c0ee84cb0fde0e3c13640ab9412015c10b800d0a1a141407e816b01963b3c123809b0cae411409686570c96))) (q (q (ReplayFast.packedGroup 6 0x10141d68a428773014c1418199a122446c27741118de2014c0b2816b02b209e40b484130942044425b84b3019e1c8438584b1028a08cc157837506d2112c16581991a0643c46934199898a4b4c6c2414581320f542258d031a120ee467b411182ca05640b58413033212e445e8111028a1fe21bec28504fa161214bc561052d0a760ac8169053a068c0678740852b11a4994426d882605a4225829503461d0413687991b3e48c46ce40a39a1a028c1be447d8bd21bf2233c6911dee468c3aa44399b4a10e46de444d823a33d21e1c36901560e0a1bfcf0106fd0eee521851280a70594029435185aa37aa178ce151b2235944a38e1a853f0f541dd405382b2014a060c5cb0bba108a029c0d702d6030402981ed8a1a1a1a029c05307e2305c90a811f0942113c23340c182d60302067cf410e5a11f4082880301b6354a060c05307e2305c06080cf09c607b414ec3c31ab107b606780c100a6123c27183f1182e128424a81a30e821cb424c84171b3a133c6ba40cfa58a014a060c05307e2305c08f84c9242a124423a9117018237346d38ddd1ab237546ed80d50092080c1e987048183014c08f9215099212dc1f8829d053e0304029811f242a124488b83f1096e0a74264804d182e0bbc067870700ee127c0f6429f80a6047c2869214853b305c23a8dad04bf0f246b241ed842a07b2121c8ab185a2302060c0c1042a1f7c32b40c18cae02e4060872883db0bc4226825f03da0a7c14e824283db0d4417781a31e261d0c79d84b107a635040f68d1a89970f5478944b19b72480c68e449f8406261a0f6c7410e863d0479d81ec84db1d043968803020a09b406d8cf88933340c4018d08892b1284233c29503461d043a1872d1e76119c6a7826d1a05119e4018d8524063422199c89d25910a566ac8d0d1b4e119c6c341859bc634841938dba81eb2ff462a8c2f052a3112029c0d702d603d408f849102ca05640298333082e061207ac0d702b2059407a4491891e4c6a1dcc80307721cca242cd231caa39446a4923100f61c7c0544473834609b63a087430e5a3cec87e810481eb1944250862504da036c07a42959006113c14a4467852a200a232c0db02090aae1a282aa889b1134789445583920a8221cd0dd1a91104632e87f2880705f446b43f5841616b21e6c04322810f0610a8830874f14d441443978c7212c21cac339072d0e2e33089b485d31a4446142e18bf622ca155c96712ca25d44b5845914c50aa625a84bb03310a6629c843b0972066214acf33240509e60cb84b70339097e71291310be5090e0d18baf0e82080c7a08d171f8e34ea11cce1b1b220c1470a41d393ce074a0f6d31d05363f1a0e9c38b1611061672886211c39052e03f8920828b0e9c0d141119a5e43c468640c1818211945eb40eb8c3a4cf49304011879a0042060c46504be175c21c40ab85560aa403b408b80a2477c1e08110802321dc5b8400d89ca124c2cc800d2006004407591eb206a063c13c40659b8e375435a8dbe802300440458599001a400c05580ea802f0fc476040118b320034075806502d60044801827921ae022c8e4823323d60a2413380c10b2644d4906865113122ebc00b40eb8116004424b408b89ca1664006912700ca400c23a80c102ae022a060c16300cb004403280eb0b3200348018185015747ac13c8283055e446c84880c080cb03ac81a81d3029603ac2cc800d2006139414a8593226a11d4247869901563e747e5808523d618647868289241a2624032912d0a0a0ba2032c47508720194280814504861c120e9c599001a400c13c818581d6125a0a5c0eb1905051606880d301aa052c6c2402f805e1b8a075c4e50b32003480191350b32003489384cb0b32074c0c280eb028a123c23a865100a61a640d187430e46020c88884551b39074e075816d028b123c23a8599001a449c8018593226a132c89281ef204a1a641e88151131218940e980d51f06011c38240eb82b21664006816508ea449c801808ba26a132c055402f8dca192c8404023826e410439e40179c32359470a82d30805003601181550046055c00680118a1a1392006c4e50a1e003436d84e50b26005c01185990d5600bc298808b00221254374849101d5022e017853109ca003436d8145002e008c3558583090a12440458658805f05141ca8022801b16647929135028a1394006802309a20fd40ac81c9005d0516272850f0046062c2cc818d1e4a14f4272800d08ea164c00b91cf09a20fd40a2823305c20da407b8238828b0a64453849f062a1262053c3bd1bc9005e0118145004615a42a0861909ca11d40538593052a473c2cc86ab090a124400b8159205a0acc0f686db054507b68168f252342205c0f682270516386c6c88dfd0dbe35921cac4ff0a8103a61ca8472811703a4006808a8473104423382391c2d15a609e802288231a5c2c08a0681ef3c9407b44039bfa364446d8e1487cb06cc0f443a78e821d0c7a08f3b2192480c67b438d880640c2199c6510c4a014c193c1a30e1a480a011c02309c90c5e1ff926084ab095471342c18c7e195432988a0856b17ec2478422852f348c6c084a51b79008e286802284db36943108d9084ab37f42b48e1e848b17542e38244849b0c2c1838e2e8493366c6c783031b29091624790328047008c27240ed8e7604da017ce431b02) (ReplayFast.packedGroup 6 0x381c1268d9a89c7460c087442f885e1612270c67922e21a6a264c1fb037d12d61858e0085d74d1c57782ea86a3387c69b8e1d132636b2178c2f106a23592258c577174d0c6e182869506350c6618c8b46895b15146e4449981f21262106c20d1d7d128e560831514dd127e0e8857a8933089c2fc84fb0aae178a24bc535092b1bc4893448d8a7a1bc48f5448594221e6a233ca5714520c4450f42a189a60a821b8ce9d129a20342d98a44819f0dc4067848c88ab0de48c5864b260d113622d8517108d10e633184ac886f19e432e832488632e5c417441b93d62cb2207c8111f1e3c221a8c3511c29103629983b0880b28c458a831514ed0fd64de8373135d0f7e14d89f487972e1c293852515f50f0e5d98b7d0d962f421dfc02b07950ef651a8a7b062a2cba1ddc65d26c50ee6859909b2112276a1d8c14908de22c21d7cb0b112a2c8a1d5ca7b161a0c445974229853627da047c551011d08661fa82192521079e11481e687331a7c573438388ae0e0a1c9c36f14f50e3e2ef8b4c87071a9c15d866f1d0902361c9808c85ff4b3c17f84a286ff103c206885700590df634582bd10010cde1ae90b4866b1e144138a5486672dfc26e8b8a862f195c03242b594aa41c44c542ab8c7e194c5ce800a8553002c1cd8996823b047459b89ad168d0a865c184d916fd0a7632a8a9b05f109e613c8b1685330a7401c8298853b00e46f0422d845a192214cc5451bc5008e06a802282070c14081429787620ebc03a8f4685230b4c90440bf85a6167a042c0bf0109079e0f38290852b153c35382bb255a399a143c51f15b10a0e4e389cd0742270a13dc27b16161374591427b89b2134c58a4279938e0d2c55a426d946a0d344e5425386ea22da0cdc19b168d09465a38ae1170a2ab2125cb4715020c5451d4133969e2ae453d8133165d066e4bf8b128333146c22c862682a71bc4296414580160f7c1e98cdc8277105c252412d957e2e14540411196262cdc1d08af081eb142403240cf8f0a491a063c04b00a210ea05dc4591e5502de5aa8a8081570dbc54040a7933614644c240a386f23a7a047c6a30d023f4478b40898bda17da042cb7d088e2e7a032cb03088e2bc2029c667007f116483e8792801f146c4cd4007800e003c07c80530a1e030200bc00b073630546358bf923d23102007c0070bb21724005839b1486003c37893471f1a0ef2007c5550dda01949a34007800e143c029800706ce0302003c0530112023c90086ed002e12d4259803f09c2138c00180070096031c21b843109d6119c0078211010a09ec05b80ab06d21abc0518141066e06dc24383988147012c403822f058e123c1cc4007807e138c2708089002e12cc25b808f24021bb40298007094203d414e403f80a600fc003808f011248043768017086e10c4051835b0196299466640a38182014a042d09122360abc2c4844d019500fe04480170a5612cc0428159007d021618b8512807f022400b852b011e480437684b700a612cc25082af046609440b485130826029a00bc089011e48043768053000e00fc27084e30006005c02580c709d6003c10880a3010a497413d80ab06d2050419b81b7019e0cca051c05309c6138490086ed002e162483d80a30175033e1df802c817705a422a40a380a6480437680170096000c27184e10972028c055812c8147014c27184e124021bb400b858920f6031c15791c90176028c01283ab02d211d40e48296802f138c270842500a6128421d84b9078a005c0e482a102a610e201fc1590112033c0298e6f0a26030401f9068819f0664029408f80a6001c04484250942033c25b84b5096614dc376811105060df418b801702b210e4227808e819f014c0038089084a128409d84e109c6000c3788f8d02220a0c13e843b1dee014425c8017019e072421c413b800e0224029813b0dda1b5c0a28f53050647420a2c089000e04ec37686d71eda46d4289413b80a63e34088861d050646d43c6851281470ffc15a400782b20224029813b0172031c159820b055e09441198219042e07cc1c78539028a1bc40b2800680cb113c0084007833612e430f8169089e1fe400380651ab1001e0518007092905160298089027602e43788f8d06fd04ee0ac808902ca0a62096c3690f3e201a067c3350785022632b850d019e022424b4111855e0d6c1c140f582523b22067c50901120aaa060c5a5101e3c7427740a7819e1c2c0a284b081472eec2a48d208113028c02980c100960224141828704fe02cc05340bf889e112c5ae40a7a5e61bb4029816502b205a428984690a5e3b444668e7526de103425d811f097200b42b581ab209a4aac1b487f90466092c24a80a68113014c06382af017e094c012813b01120ea476883ba8183028c06092f30dda014c250816502b205ac2898279055211a4297829506ea260c73a856b0b4e047c25c8369117a02ac1f883bd090903060518053055e0d6c1b0816502b209e41b5812c8147014c088840525e61bb40b5816902b2014c0b28111080a128405184b7096603042d2825304da106c07a91bc818305ac0ac8165092209b2051c1110772014c0b5816902b20594025936f0336047c25c8405050e09fc2779215255601d494b84910ff2092c11988f90182032c20081ab014612562a48d7f1c6a1c246fa4405818e0abc05f8253004a)) (q (ReplayFast.packedGroup 6 0x46c6518f1f021e48d40d490af1b5a009c06880c900fe34442818e250ce204542608e231c3e231c07383e123ae09bc0e0871b04660c7c0e5870311163852281c07f0856432438c81650e761eb470c4237846e2cca280d2d308160b5c70a87871bd513ee0aa8dac89d7058c68844e182ca3862266cd37084a432225ac14d1ac9128e3a087430e5a1c8c401921f2221127e23a84e6891704ac90a448787c20f541ed8e231c3e387421a84b31fd512160ab8dac85ab034c88c82d51ed111de10d88908113143404444038a9635ea163c54b1c6102261ad840322a204f428482c7053a1444044446785a642aa044c96d12ea25944b5808912cd0d3e1a791b712710b1e1ad84031e0a468411387db042202848a9850d1eb20a141594141858e05047df440381420d6c11390e487bb28b42248a3a87270dac1c943ab8d0a249a1c1c07f01a61d043a18f410e5a1ce43918c19100604d401d91110d160e0a1ccc32d11bd0d7630e86170ae50206185808123b50ce669a83071a550c160738eb2826304c49044271860a200a046c6af044e096c19c882b221a02342c241c786ba17e411381c1057e4184946836304e2071c4154397a3160de4325835f25410e565798ae914e6142c575850f15ce198429286830d46250c0cc82fd0602241c3dd8ef4872704bc48843738a3612121b0c60f09c10cee792819320050bde17b89f485ff3a0456242e78d0a183c17342fb87262ae217cc3ab15710bde4f789e906222802175d35b14f50b9e1b985c085832ac41cc8af2800f001c17340cb800e032a140c00705010aae00388f48553001c43642a3800e1fd214ec0071dbd0a56003885281cf001c0734283800e121a138c007072909860038ea484b7001c2f142579daa1b3211dc0070d561b4c151423793f20dcc53d42298cd2199452442198cba4d8c41087d50d4218042c682ff0f6907f611489c883cf01b410c41d18a3e3e1a067c60f019d06963368294828b0d7427541118c2e079a083c0370f7903e61ea83dc81af18ac1cb408b811649d2060d1a10675022e2dc892a808319ac245401784062eba00ac64b01150046291887a801717d423b4007800e0184005801704ca143c155400b800e017403082ab0016143c277400b800e013c25a805f0ab20aac07c81cd14da01440a2805d00b60104030800b006e004435f8511002a3c4c2954017800e041c25a8051009a155446584fb04ad00460038107096a0144027804d0aaa339c6218c93034a337a003c555000e0304008816702d2057c00b80f91536168c29580f90a92160a008c0c102be005c07c80c1000e3fe4288850f02ce05a42ac82fb0022073481e8c68802f03040af80168183001c32385d10aaa04440e880d701f22a6c0b1850f0a160594469829d046e168c2bd80c108061b9c5a785830a36119c53040c181f2030206bc1d1022208ec0fe8165046e1bc406b42379d721fea0fec23b03a20444003800b0736191c32986550c7e2f7487682a902a2140c28941d1822219542aa81fd04c203e40b18ff903a2096c17c8271046e2734288850f064215ec4dd89b9136613344db426183fa176c32a85c9047609847fc81d104b60be42b482708477058c08841fd82ca044206bd0190ac1005e00386f119de15246364007802e05940b1815f000e054416090df203215e4060d23521a9005e00382ab01f22a6c32a80c101ae0bcc2aa85a30a1e1444469800b07363ff401b811102ce055475e852b1e9e160428080170dfe3cec2b58c0d05060bdc1a38883157a128c5ca4111800e0aac07c8a9b0caa030406b82f30a1e14442e640d7818218fc155800701f22a6c32a8217218d030600380d701f21afc28780c11071035e00380d702d22b2c37882ea81af05640b5800702d2327c19083610b12085c2e885db25320aba003c0070556059c0b485110a1e057c7fc80f90221004632a825b00220bcc0fe82371d7a035c00b41118ab2044411d903d03990bee8d3823a85ef2de42ab852c8223155408e914718d5035e2aa89cd1fa60bec4f04007855603e406b800b0caa156400385110a1e40f40e682f925e21712003c2ab01ae002c288850f09ca001c08841d18caa15642ad81d085571bc42aa859481af035c155800b0caa156417b80f90a22149c17a849e8a4f035c32a82f701f2149c17c832085ef1bc417b40d781ae0bde155858a85d7195417b82ea8b2b04749a2423b8b92176c130855504b60044141811d04762fe22c5c00b0736245c66a93468b13085c32386530caa193431f90c3216e22822adc52705e90046154800b073615545de855b198200445b74583997e002c6758bf70d8e31f2160c6470c9a05fc0bd82c08ab7002c63b855b198116062c0820703f632122c0ccb103f232422b5c00b17da4874624456991a643622b0c5790016330c6798bfb0d8e320224fc49f18190a0e141800a846f08dc11d8be68aaf252c2ab807d047a1652295c5790a56002a2abc54b18f509c60058bed18ee09c46604115897e0452296cba917c9149e2ac90e083fb149c5d181fd18e914ae62b8c5f17ca1b1c635452797463252280c047008a30d227dc8d511c6162c46c44b580c2017c2d4433392e613744b34305a1524552124c249060a12d2150c2a1066513ae85a86d921150a2e1458970887b255c4b9831512b10e361c6843c849b) (ReplayFast.packedGroup 6 0x37348fa802b1b9a06d40158dcd034610946b2802b220604bc0368d9101aa01fc05287410e7204dc278807106d6067446384bf0a7e3fac19d82591f6d01c6015806d1b22373470d8193223d01b66b280d5005600cc097803700fe010c0528c9d0202065c1b580670e821d0c3a38f410e5a1ce439180a908ca432c09a86110d160e0c15e80130442102c13a4013894210940eb81db1d6e004c1e883b5070e0f1c70f40678056068c6e6403780563b1c6e6402b804e36440338e2502ea05fc0c08dad1a6e386c03f802b1bfa0c2c01b871b0e321cc439d82a71aca0e640ae8e18806f019c712817f02ea36b40c08e1b005637f469b8273183100ae03684a1004e36440338e2502ea36b406d818102fe34dc0228023009e01c401b802b035604440d981af05260b246f583cf006a387c2548e230252056c03b86eb048a0c5a01bc04f0046233c038826700da009c6c880671c4a05d46d6817f1a6e0604022802307a2037471184a91c3e0fac1f38e271c3a00dc60c871b24be499c70a8201041a37ac111829281bb019c712818102fe008c03880f700da12840ba8dad1a6e01fc0138d9101b60fa470f80eb245614fc38c84f101d901c602780671c4a05fc69b81751b5a008c06e8e23022a07ac2b2807107da0fa4081411580ce38940ba8181045e04520adc07f07da387491583891f4504560338e250302386c011811503dd040e70f8e1d07120a7a06ec0671c4a05d46d680271b22036c0c08e1b0046037439981031c2a07a4817822f0229037603684a1004e36442548e1f01ba389c748910d1bd50456792824281bb0fac2588577077d01b60338e2502ea36b40138d9101b60414397817f1a6e1ccc38e807f0152111c03640718046233a033c0271b22008c2a28e230252019c69b804b018a1b2403b8e1f07da12ac70e91ef0f421cdc06e40678a8a388c0138d910046019c2558e1f00a20fa44674067814a019c2a28e2300e2041e1f683e906a101c601188cf00ce009c6c88dad00a2387c038873301bb200c89140718e3a48aa033c4b502e234dc21581731c3615147118129004e364401180d31026387c02883e90d92473468891f90e361c9439881050206128470a8c871d3611d48fd40238046009c0384023820e386c06e8d6500ce388c0118dad022a0c4c0f9815b1c4a061c6c882f101a6085418d8e2682b7019c0a7cdcd0273151c711410780ce388c0118dad02e606346e685471c49037601184fa81930b2c13840719b22008c6d68115062605cc0a6814f047235942338e1880cf008c6d6807100ea019c6c8815102aa37346b284a30345019e0118dad027222d4033406d9e761cec0b18d11246634dc0be80c88047008c6e6911f01ba01b468880231b9a07cc0c88d91090e47a206ec0231b9a01b4688803103e60bbc7898d371b9a068c0da87431e76111490140bf817e3862036c115004601b46e64023822a009c0568d91004634dc0be8e1b02061cbc391873b019234440b0815b1c32102c6b240c99c36009c6c8807d0305008e08a80271b2202b418981f302c634440118e250302386c11c8103225e1cbc3998f3b0e2a11149194023804e36440af8d6509c201fc20582d30e4213140118f410191019e06e8dcd09d6019c6d68031022a387c06e8dcd004e364406d810702f21cca0c1c39909c105e602481f306a5041e0138d910206041470d84ab0302389206ece1f009207cc06e8d110062132a06ec0671b5a0454036c16b02ce386405f8d6480cf019c0368e1f02ae344406e8dcd02f20f5c1e98e230b6e387206ecd111b22045418981071c4a063411c80dd094212a471181550b222f546b241079b2212ac06e81891a6e10b48fc871b0e62200c0aa8d6481bb04546c8831304720372033ce1f004e060c0c38dcd1a6e3894216815700ce3442036ce1f009204540f9806d1a2200c40838dcd004e36441ea8eb70dee05e43998f411b5a48ac06d8d37020605f470d4179822a009c6c8831303e605c40b981751a6e08e471283cd085a2832083c06d1a22104c0f98e1f00920f5424e91411b5a3d0408391f90a9205e469b41079c3e231c213817880db104c70f8049022a0c4c0f9841f1c3a0f6c01b806d020e1bdc6f58425118e109c3a88215041244247128dfd04aa099c0ca819104720792036ce1f071200dc1ed804903e601c4036807508f21bdc3c887511e32389c3838dfd035a041c21288c72212099c0c7410780920f6c01b81f30dee1e6440e807100ea48c40838980831f04540f98fdf03c23644181818f1c35045670a81151b9a084c6f5803500da01d403888930436389c0f983e31bfa011c78941798316389208ac165004e36441098deb00da01d403888931bfa38640af8d650e9a058c19f40c98a4647e2056c0271b22036c06984b51b59009e01381511b59009e08d89df004e05e458e806f015a057c6b292352186385469b80c91a2201ec01980d5039643cc13381150e1e480c90291bf0826387411981651c320cfc19483c10e46389c271856c822b057c08a8d648397057c6b2871b022b1c9428084e0815b34dc212842b118e389491d84bf0811009e4ef8d3702be359408d8e1b004e05bc0bd8dad1c4a035403f81651c320cb409a873d0e7e1c9438e840b1c2a10ac03f80ad04e64b4c6fe82cb2289009e4ef8d371c360bbc0af8d650066)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc29e86f120063e345618a6f15822af410c8ab68103163430285e90cba1ed49b184111342011c13581d91042136426f90750faa225c38092ce80ff0de4246407b946629e418a8b2280e7164c906407180e214241c88b4880e301c41a48abf089e1424473407180de28d42828a3b08ba28fc51d8a3100de28d428488e70bd21f8c41087b1146e23247d2858700e641ec519406f80e228bc51f851914760f742f4887100dd01c60388a3f144a0e8c518807b1f162d5450e407b946228fc1d18a2514764d8c410881b0f623c0c3788f8d14663ef44708131155101c651f8a3b0a1a113c473406f8a1a28c2036c203040e188a033c305097640d2031c6f11e19010e04e822c806f038c8104027804e34f40b280271a7a00dc69d804d1a56017402f8d2f03461d0c18f81230e460b2c01d8d26806b3e0400340278086009c7b58d30804f013469580511a86013c69a803503ea018c0b380271a4d018e0318d41009e34d4021804d1a5633dc11e874d1a4e126c8b24063809e34d40fa8035009a34ac0288d4305de0f4c0318cf7047a1bfc3a68f3b1a4e46fc0aa8d2c80c7018c0b38d2680c7013c69a81f5006a013469580511a86009e3b1802680870b2c0268d2b0086349c01d87270e221c8c01980371a7601446a1804f1a6a007c17784c91a92018c69882e300ce1bfc4e0804f1a6a07dc003801d00be073485c8233021633da033c0511a86017400f805f181e0f4c1eb8d411a8a4774887828280c70b2c0268d2b0086349c01d8727006601446a1804f1a6a07d44424043859600dc69d80511a86013c69a801f00c20bb407e8d3102ce33dc11e8ff50b6a1d2c1e9870f1a82486404c4037809e013419c888e805706043ac402785ae00ea003c02b1b9a009c6c880371c46019c2548e1f00c638940a88dad000e01bc0368718800f00ac6e681631a2205446d6807d004e364401b8e2300ce12a470f84a100c638940218d65015a001c2a08feb09e23edc09b923d01e501be21a84cc80db00ac6e680670086359401b8e23004e364439184d32221019e0218d650056373405680271b22200c262872f02a23cec39d816502c636b470c8d110eee0d1c8df4063806e151471140438056057c6e64037805637340b18d1102a236b403e815f1aca059470c80371c2a102c3938711005637340948491073900de0158dcd0252009c6c8800702be3594267806f1d1d00ae0318dad005613fc88f402b8a923894015803700da36440318dad02aa359400385430942010a015c03700da36442a58e2300ce3444015844f001a1284239402b80e200dc2a58e231c4a122c713806d1b22018c6d681551aca00ac70c8007194232744c5899b08b2419c3e0807b094212cc2628e1f0e6a0b6416789a50ace200203dc54b09ca388a01bc54b1c46018c6d681551aca019c688800708ea123c70e83db082e020c2a487a71c4a13fc01b85410a861094006845280e338540318dad02aa35940388d9101a600ac1488e188057018c0154071800e018c6d6854b194a388a033c48500c7018c23a812f0a96388c003806700e204ac0368d9101b6139427784911f2e128470e8e1f020e04141c490ef0e6610943ce91fe80e3019c0b38d6502d602fc70a406780ce04bc92d811680db152c7119187223d019e688854b1c46496c90184130b6d018e12f81670a96388c12f84931a220c9c003844f131500de2a58e23094212dc8808d90805705646d64023a2b24322009c571086644a2003c0071c4600ac0314007805637348f9801302ce004c79d80071a6e00ac6e685491c4a062c092811680271cec3918f3b002636440038d37005637342a48e25031636b406d84d11aca440c969866f0596008c688807d2406487479b8136804700ac6e680071a6e1524712818b1b5a004c6c881951c36089470a812b00462eb40614013800e34dc0158dcd0322447a003c02b1b9a001c6d68013031a447a009c0071b5a004c6c881871c4a386c09f80670e821d0c7a08f3b02b2055c688807b1f8e47e404991db04ce109419f8dfd03a60cec47f4013805637340d187410e5a040400980071b5a008c0aa8d6501a6482415382cb1d8a08e2009c0071b5a00ac6e680131c4a061c6c88037094205546b2804384d2200a01bc0071b5a00ac6e681571a2201ec0098e25031a386c0c38d9109fe05540ac8d651c32034c0408eef05ca48246fe8267084a0b5c29f8deb1e4a23fa009c02b029d001e0158dcd014a00ac6e681a3006e001c6c880db00fe04d4110814b01ba0b2c038836b00da010c3a087430e8a1d1c7a0872d0e921dd4054846521961844345845b057a03ac34586111c2a09d41768013006a37aa075c02b1b9a099c0118ca1193a23ec6fe8ed303d244343af81ab1bd6222c40081c30cbe0c7206ec02b1b9a0294011806d00e2001c6c88fdd1c2a00dc06e861101b60dac03f814b026a0fe41108267005637340118ca1193a21f447d8dfd1da60f94886875d1bd61dfc191876d0bca08fc1a282d104ba26c206ec02b036a3732052c73b23e5001e03680a502ce34440b48ebd00e2064c71280df023200ac6e68ca3034606d43a1842d1e76387c08991bf097a130c003833e814b01c403681931c4a00ac6e68493027101c6015806d025e02940ce8197006e386c1398dfd04ce008c8d4853b03d208bc121406d8056) (ReplayFast.packedGroup 6 0x132470180090e221c7468c8055245608cc1568d3c801305446d940018f2a1c446b683e907ce38fc71d931f082e000416e8097001208cc6188eab03f6380a002c795009a0f44066820101c238fc748871500d20f646cc8d3d008e38f4701827f000903861e883e907da38f471d8389082e4b9a064c91f23ba0a0416180fb05e903061278608804320541cd8211198a03340638e3f018235b498f80211c56049c23b8e3d0aea039c6cc84a901920c7a060c0c71c7e0334108812101be03842b18d991b66460c71e827f0952264c69e402186260084014821101ee06bc0e7403782de00da011c42d004502a60018ae680bb052402e409f8c320a7204dc6a5051d024637680e2811b143c00fc12316250076157800707be271a00dc6610d0a1a8c0cc82fd1285004600d85f905be006c28780110239006e2fc81390262006c1b38089044e0504285810b003a05140ab8263003e030432b401f8c2609843468377011a4434217401d8bf204e4098801b0c26098434681410a16143c1b386a91e0e400c37386bd003a1264773809b02ae44348a880eb05d215fa00ec6130d1a022411381410152424404f80cd01fe098c0b6910d011a08ec77b80e8803704e409883670642143c97c82270bf2006c945826302c6055c0a292b322364244277801e803704e409883670642143c97c822702820cac11986a901224c14983834102a2055c0aa84992236424408784ef003e145449f801d00361eac1a78f7a803f10f400f4091826204e497c83670112142c085850f0d5206c410884990122072409541318262042c2888f5a8297113c57341398a1e0476085844f023904d62238af88263142c098810b089e144408586030a1e2b9c22c8a2d0a3619bc3bd8a72826314443b5810a8247113c091401f803e373c2a28dd08257258c4b6896b0d82259a092c50b1665048e2888ae6823b1444160411994ee2ad45c28b14822f0e5457b4115861e2d2a088c231178e145c5e0410ba14641b45a3897f168e0d9c2fc810b025e4a3419b91512116022437786d715e203ac2238b02821741b4088810b21150446377801101122a0433f824b15e20cc47dd92ae821741b408584dd0a1e0d9c35483630a22329c0a8815707860ddc24c83212122446c12584ef0f55042e36186ef194e0e4c84540af878a02ba084c65d06e1004600881c6820f00441d841038022103207ec01104a503de00885d281e3004427c40ed80222462075c0110555037600883b2816b004405a40c7802203c203bc011116d018600882e080bf004443c405d802211ba02dc01111490146008846a809f0044451404d80221fea025c011113900b60088400805700440164027802201da00fc549058d006e00d8da0803b100c6aa401b8a96361a00cc0dd1b95004600888f111ba23542f3810311d2199400c88d10a12113c45d4019809e146c7388ee3064a22fc46586811dee2362008c0110036006400e80c71225007607b8027003e0072013c5370a76212200fc05d00b606a429d800d00ba016c0d48051009a00ac29e8d9b1c8a2424723401d801a0a64421853d117d006e22588dc80332314028804b00be018407e80190d62238c2d5801b10d621a42c680271caa10a441d80ad10bd006e02f88c500c2238c2d5804b11ba0424013827301d5006647180ed01fa231400d8019003a007c02f80610b56041c084895d018f031c29e884e82132314085858d121e0424425410790be21bc06386190a6214dc29e850f0a2a041c432886310c2219c7f3885c82170dac027804b0b2d042629e80c681db238c46e88c501da017c03085ab00a2012c2c685e1004d03f61b586ab00b6013c025805f051a215c2e7861b1426096a075c04b004e014402784291c11004607e86b10dda03ac0088535108500460088842820f0144025838d0a81004607580fd0a76223c35880ad118a22fc07681070022112c4964107889624da076c44b128100461db868b0896111c00880ed11ed03f607e88dd0207113c28888ba81fb03ac4a486ed0daa0144025844b089e246c123890081db143407640f78096014421d88be81db24b4269892481d7012c028843b09122372058c5191ea102be83d83f11dee083c348861525b603ac0f1811f00ee10ec05780b1107d03ae83d8461242a4b1c83d40e3855e2b7400340c3815a030c07183970335038e28780ac8187038c056850f0c324c34061844f0581038e29e80eb015a4bfc061837b055e0de4006850b01c503ae07580b906f614f499f9265021103ae05682af001a030c29e850b072e038e28782f705f209ec1d790cf053623f206ec5490959030e28880ad80fe02040cd808100fe2afc5408b49057a2cdc2828b2d015a193c59040ad8e5601fc0408abf150202b44ff8b490a7a2cfc3788f8d168e2c8432e811d057a1a9c34487d308b604bc2318b2c817f143457840ad8a7a1252054c1e70565029610f834b066a0cba04ec665161d020e345844c8103020c29e848d0de20dec8018f8d013a2a144f48a83010229fa04ec6f11f1a003429e9003091a0dec04e8a03169a2c945a181df0b1a136470593511cb102763788f8d0a7a12341bd836b010601fc2f49003013a182c5a0830d0d76000c51c409d813a2c8c45489f6813b0af40069003043204742d184071736129c72c40998632024e15780068107)) (q (ReplayFast.packedGroup 6 0x69a012c025000d01d60018a2480e70d5c0a682bf0ab901b613482a680d7137433086790a36002422c8943056e284418982f50f5e4a7a034c6630cf21a8c28d8459126610c431a86370115019e367862f013501862a783a107ee17bc10f84590d4e25140de81a50fa21f6436287e880b34a3c0444055940a3be402a89fd13d21a1476c860d13e6147c28d89f726b227e202ac6cd13fd013615f81c105e6157c0db814300a101261438b1b0a362c9a023c97103da004e0098963089e25c2009c5090092259c4b58459008e104c420883d12e60ccc330801312ee146c33c8a110d9e202c49783091db9004e4b98971089625941ff85372402004c04f906506d625bc4a889530eb62562024c96712d611644b484d30a2e25c44b984e50cc219f402489590a2225d454f838b1f4e211c4b787b7101a035a024c97312d225dc2a186ef03a1011e4b8804712ce25dc4af804912d62564339882d0df22a7c2838974809325dc024851112e901264af866716aa2562023c967008e1444284896b12ea2a7c40d8f031042199c4af86a708b202c44b283ff0a6e4804009896f14e22562023c51112d2134c4af884112ea199c2f48a9f1046208440d87e70f621da47818aa9008e2544284896b0a2e238479187f10b3e16ec22883ef00da06ec16d404792ea199c54f88210f62181c1cd844b12ca0ffc2fd80a108450116410882f1ffd00ee3d787b108e220847ff403780960aa201ac68308b6284440d86b90b5e16cc3b04033855e00d2018c36921b20002014cabf01562d2a013c6a706f900960fe8b208047115403f402180c2022200bc0af22fd004e83d8ef7041e0f14057861508860a240f4869108da01ac63f40098d4a0662002c2490499000600b8e3f000a36640048d6d01a6008469e8f7b0002134c0a881631b663464082872f0e663cec38e9203088e47e2000c0051b3200246b680d301e6005c71f80051b3200a42548e3d0942151472083e1001235b40198045198a1c9c75b80011c560b540fc8203040e37c47018e191c8606bc2bb84b10026030472e827704b500060028d99008a00246b68033002e38fc1f087271d6e00a42548e3d09423dec0008007040a07dc0118e428043005c71f8021002e38fc0048d6d000a366401284d709b64402012c017006e38f47bd817f02a203146d98025084a058c68c803b0062005c71f80091ada00146cc802701a600cc022807d0e0a01241c380f8804b031400b80051b3200246b680bd21de009403c8d1900aa00ec024802783e6011c09380268093034c019804524ce486a01dc0c5135100de00b8f7b086a0314912817f126a02f47418d19215a36cc0438cc500620d7412d841d03b900c600b80091ada38ec98f813a805300146cc8009220235b200bc0051b3200a47208017001235b42a48dd70252440425084ab1c7a0fa42764029806205440144031802e00246b68db300620f246eb4031802e13446d98515000a36640048d6d01a603cc3908739220206840b1854d1a321f2c252807d1dd610543f881368053005c0028d99001235b48fb8dd6802f11d40028d99001235b400b807507d20fc471e80291006128427240299c8600146cc80091ada00cc39787330e4613241ec8e031be206bc909803a8003058c000401788ea099423a8dd71f8a38ac0028d99001235b4069920903463d9400b87410e5a0a9c183910d1c05008e7568e028013057c00484931ef500267bd84e5000a36640aa8db30942119439781671e76346490184130b6e487471d40058012375c00285491c8100260048e3f000a00862a28e40801300dc6d98021097238f425080051c820f5400481771a7a48ac4c980230e3238ec1c38f3b02c6123c68c9229075100260028e41004212e471e842707aa012425d84a1198a3acc0338fc9005203940e08d6d006600c471d92310f42190c004805880630a0c1d640218236044c81a82a51b66037c6b6811b02ee0bbc69e803121921c6c01080731c5500c60028e41084a10b428e8e3c80431c9401980d10626002438183d1093e03ca002c04d02f619c400240099c5607e4101820703fe011c7018e191c8637c40108e3a800b001468c81630099001604b8e3f00d236cc026811b02f6001471e84bf07c248ec48580d11ada00c425284171c7600240238704806300c423a931f0012314c02392071a7a1bfc2099256800b01a46d9807d0062025c7158e3f009a05ec02483d7018e036475b870f0e4e0254209800508ea3f246b6931f20864b4c6f882cb052d001671f83d7006201240638eb70e4e01a46d9804d22060012063c0691b6601f404b804d02f63f240238054812f01340bd9235218501a60a8804c80ab38ec98f8922809b3dec02681910ce101360268e3d239e36cc02a8d3c809b047c02683e909ce11d48e78db31bae0f242498d6c80ab375c21481b4808f38ac0ff80471be1013625b8f7a807b036c0229156802f03bc71582cb1eca005c71c82690079005e13380171c060c1c0fc875323b1005e13391a504fa08cc00b8006808f38ac66281f90406081c7018e191c860a0401480c8801301241778c531c79000668c8127019a1e540008e4308ee03740638e3d1c7638fc20b8441000b057c6b640019a3200040028df08003346402682170012011c0004009801238f2023c2ed1fb9002668c8031037e) (ReplayFast.packedGroup 6 0x7c02f400f801e04bc035866700a21adc000881b00ba2afc0258051016201ac333835b007e01e2025c11508e23c0c0608b4f0ede0b140a383750d5e3c5c59f861700be3b5c08680b50096082c06585a521aa044c3fb405f965a4bdc581405d801e04bc0cf8abf0d5a01ac33386b7103611c4028800100be08ac060876f00ba0dd40a380fd058a14cc1bf80990a12021204cc06b0cce1adc40d84711e2e2cfc30b825b0bca0264342863d1605026604c8aa080bf11d4009805f01620334078836b20e61f344f6405fa2ee39bc18b400f80d6199c007819f00be030405380510d6e000440d8471157e05246dd853309fa3b44066c0b1019a183c1cf8b20819b28542948a0e81630d6c00440a78182003c031c3a7003e142434e405f808e003c03586670d6e206c2388abf019a017407e853316962c842948b02801f2cb402f806b08ea018c4b082b510363c0c4709067132a029c832800e80c701ac22c8667019e1adc40d8f0320ce02c495185150a360fcc031877d173d033e03586670d6e206c78188e120ce2b5428d92f315c1017e23a8013165a1164035866700be1adc40d8f0320ce02c428d8ad1003e2b8202fc47500be016422c806b0cce1adc40d8f0320ce02c428d8009003e2c0a049c5090125030623a8012814f067c05340ab808e04fc02740998a522a5a007c00f1355024e57880b30eae2bda03dc6790d46115c82592a706021ffa00cc0bd0032136404c406f80060092010c2bf201600841c2406184ae2a7a01dc06f146900d62928034805f199c01d847e800b001406c864b12b20e9c011802f027a423c06780ac805f01ec1d380230c590016023800506f204f405e802e802302f404c400580c21b6c36880110a2a192c82d850d0a0a011c325908500f61a3433b813d25fa0cf41a18321068a07c41dc8005104204043dc87d50126136421c8f0f1469024e51e82b90cd2113459740118da21b6c28a806100f61a3434786770c961394842905b01260044011813d25fa0cf41a1832107460d140f886b7000a208440d81010f723c0c77a8405161a38cc80982a081271b6c34784e50da20e9c98b83210c8210f47194061808e04f404986db0c960cf4030804c8127011c1bc8f29017a018c04940618d1a023c056807b06ae018433182b9008e0e9c011804f00fe1a94055407b8d1a1a3c32580c1163e2c8c32e80d91392036c4fb9305068a3ea441087d506ae01ec9678b2081b71a3c06c826700310366325835b010f021c02340c18d1e2c0200cc0bd0031008601082851e09024e0608092819f27a453a8a7b043a26f2048c44b00fd00260048090810300240404071801201c2037c00900dd018e0048062819b002424b40c980120e3a063c00902a5031600483908187002439540c180123e0205ec0090de102ee0048b3a8167002457a40ad80122a1204dc0091405023e0048b42811b0024561407f80122c1a039c00916a101ae0048b4880c3002451f405f8012144a02dc0090bf9015e0048b1680a30024376404f80122cc2026c0091699010615d86a1105e20b440086f90b6100ce00482788063002417f8b50804b0024018401f801202b200dc0090dda00ca008c2af00fd002606c801120da004400485110006052a004c0090c75004628880110181006615780248023004400c8475089e066a00cc0190036004400f85bd0d1e01340dc80410119006e008801900362d3a026c1c106b20afc14a804f009a016a00dc44f06ca01ac5a3401980120064008801b146e11643a787c10f621f0c3d1851b0cd6113c1d08041090208d444085a08037146c48684dd00363f34510401988ea2d3c05980128023004423a82c080230024516801f15d2004457b835f00d62bca008c2bf03820d7c008868f26160a8c02f805b009e0abc1c0807302860554026805110b2071490680070db2015c00c401f8a1e007c06085170a2212842698061022e3f34046c44f166d021e1bc901680bb0174960406993e60db453a406785f62cca004c00900c31444008804701860c5a004c04700c204940308011010e002405e80618a1e2d3c004801100c2271c589834726da29da030c009169e01840468067068e146c22c866f057602ec0478069167d023603383470a36116433782bb26da023c53f80698576146c1a380cf00d229f406380b513d1019e3378011018901865a78009002201844e3866f018901865a7800900c22c3c10f8b3715fe17ac301806680c3087c2a785f100c214445738af115ca180c04d406180c204d2004cb4f0012030428d80c88013030428d80d9037a19b4066808d05721a1400440d9802214444e1844f139d034629c8ab681830304285844f16590336288808d0fb229ca064cabb0a160d7c09e92e30a222ca453e808d13f60b9c57640c791122a04446824114f103165aa89bc8183142c2a940bd868e428c285936d14f5005600a857c81770dbc93e8e6b0f9901a60238069016700440618511062d008e01180c28157116c33e85511fd20e9204fc44b087d025e49889fe80d3025c279850b0266146c034850f0231025e279850b008e198c165835f011a3c6c26e80970a3601a204bc9f9046e0ef41b0408b937e0a6c4f740878a16272a034c6790cc6250c26e8009059a01a42dd80ba80ff0a2c0034079855e106c00340438166010a015c02b00a2))) (q (q (ReplayFast.packedGroup 6 0x7c0068b00803f015c02680730cf2007c41787d51dba19ec2c3808f20f6024200fc8450cb6013c03f80ab1cdd0036039804d00ae13542508661017a147c85284e5105e20b467287b90faa1be403d800c803b143400f40018826014401d801d006200dc0008dbb02a20a62000c0511afe000420980d50072378c0b18d2100fa129490180610e160cb47b0403180a2104c018803782ce05540af81848063134400e80510a12143401b8d7f00622c2c586802f08fa02bc06a8b110d020c94314866924120dca018c0511afe134400e84370076000428480370bd2199c3f183250896209434086fb0a9a00c423e8b1b15fa02bc5954031834204bc06a816d241202841a689d0803b014401d80010a1214342f48b33163200bc22c8667153e3e9c4eb83ff10421f2c09787b1003a13442a6847f034203bc0b680a10842038c1548030803b1424599850d16322a7c40d8f031cbe0ff41fd85bb1f4e1f742f489d7003a00bc01b8051007a057c01c8de2807b014472b84db164e23bc47584131afe3f6c06a841f200a34845a280950e1e1e3c37a870323fe07542c7856e80770144209816b02ca05640c240378076128401b403b8a1214345998757161900de01b80510a1a104c2728e570532134c0b1815f02a234846bf84a51b7500de2868b0b164e41e43428a78805f112c01b84f103a600bc584403789e2074c00e8af9161241e43428a74803b17a47388871163100663f88afa800f00dc0028051002e0abc004801d000e146c030804700320a6c1fa4017800a005a01bc005006e005e00b801b889e006a01bc0050012146c017c40f0047143400d401f808e0204011401b801e006c02380810c89006e57b800f003e02cc30185e90096011c09e801b007a0dac3f580ed262e01dc28a802f09062ba200dc0370166180c00f86c300a200ec020801b15d6407c022403b806e011c059804b0bd2180c00f8f1b068a48fc8c98685151500de00f8047027a1b0c01d8051007e0dac3f5822f00b601040a38036807f011c01f804480830abc020404b8cce02a4114403d807a01165738003016617a42828aeb145a29cc33483aa80831bcc003403d807a011c01fc5150166199c00f851b15d6041c1a2927714e500f603080b28077146c2908b52803f29cc55880b3003e1064516401f94e62ac41b780b3003e2b9c333935b001d00be51684c7016500a6013800505f1009e013802908960a840178311151e23cc1dd881b1e0620843dc81090cfa145c27b8ef50b3a166c01e402f8776206c78188210faa1ee44d0865d120a2dfc5c081090cfa116c28b84f7089a12bc2ce859b01ae00f2014c027008e030c979802908960eec41187e1123a0c441c58a94805300140644027808e02042258b0480270d24009402380fe1124059401b86d63ca449e400b808e008c005801b004e00bc0288028805f014400c82af0bd20dac0718007053626f48cd882d0df21f8c001801c80530abc0458006804f006c005802306d6011c1ba805100de2b14537847b1569006e005804700360dd4046401b8046006a005c00b018a0cac0118051001601bc284807300ae02b40278b550cd602ea005c02300162754011800b06d6029415e8a868017180c1b5800b000617a41b589bd233620b437c87e3138d008e023808101220dac02380050102000c2258ab314ea271495b8af88043199c54f8fed1551007e001800e803300649768019003e27e40788096803f0014502800f0136279409e80190fd626bc1a6860313d21a142744019800a003c1b5809b00aa20b437c80190562279200cc09b0bd2000c3f189f4800b001405e905c800b008c0028096802309fc7569260800b02f4002400d815a2a7c53b4005800a4be402340058042003c00f800d04ce00440028007053616fc00c8321231e26f2010c2670042008c0078005013e001a011c023008d008615f8355010d007e0518046802f008404440158c960052009c0710075001600280c6801f011c0078027003e011c0148b47008a2d2c035865d08c200bc00b8f930d66004c096805915e1005e01f882110361f5423887c700d6197401f851b12663c5c2d78b3f002e2a5c21c84d1008100be01f851b005e206c23889331e2e1ea459f80178a72005a017c06b207200ba022cb470cf22f6c5564029808e00a41ab806b168e197475889ff16962a0433a80be8053094401f806b005214344398af0808300fc035851b1ce21acc40d84711e2e2cfc5d28b02803f007c0234013802601aa00fc041001f007c0078b130a1a0192020cb21007e13c4088806b00823d5c3328b368083003c05f8b12805f003c0178a58807f2cb42828026805f14345264027801e2c4a009c50d13b1003e23a8013004e2cb4017800f00d6199c05b8b4a805f007c013806b165a2c0c97b87c5104a2abc59b4027804e11a484a80f4804f2c840138b4b003e03d2013c4d308ae003c03586670d86147c42d8683005e014402287b9095e00fc581853319da009c036403f89a6147c22b8683005e199c02287b9095e034c42d852900824822007c06b0cce11d4007834500262afc01f8b4b00962cb408381030a5e2c0c590935d0125012e035803f00a62d2a01fc06b157e11d4009801f074e2c0c596851910e217d497c89ce801f011c01f8063001d00fe00780c100d6199c35b881b1e06) (ReplayFast.packedGroup 4 0xac00a83ca8013002c9764007802e000e00d850900060004033800100062ccc006801f161a199c17540038002000c02380810f2d000e284801a8003006c00680470002001402c813d000e00bc0218ed7021a02e430e87a5028e0dd41ff820b21aa067440480150a720042000c0470896000c00d800d156600240408ac50a363b8c068800080130034333866900ea2ad2001c44b002600342f486b9008e000c00e8009145e0aec0108019001201a2010c66925e62bec0418a748033000c0048a2f0576004c00685e90d72206c73f8f03008e0074318832f13e6170c979801880070024001800d004e0072009c01d00120034278832b0026000c014401d801200bc0064009808e0204195800d00a2007401282cb00622a7c011881b00123c0c0198b2700423ef42cf88e0806702e400d85390f1900c6278808100a201bc00d800d00662c6422f8035000214e4585401d808e007c00e802309e2020401880490a2a003454f88230fae199c00d85fb01420ffc211900507362d148af8b3c8063003454f88210f62199c00d85fb014202040008539164e181c1cd92488047003433380470102006c59a851b16aa000429c8a78803b020400d800d003a146c000853916160274771401da03a006a006c00d000a032400e800d801a007e2278022801b)) (q (ReplayFast.packedGroup 1 0x400d800d0bd22ccc4e5860314f61a141368a350cd239b48c98ff310460dac11b87d7045e010c3d28147005a2ca427a8e67196a2cac1cd85870c2e) (ReplayFast.packedGroup 0 0x1e006c2848003000e011c004813d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26368 : (runProg 6 (evenMask 217) (s26368,get4 s26368 0) p26368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h32 h40 h48 h64 h78 h91 h96 h110 h112 h114 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z7587 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4299 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1162,Z1162⟩,⟨(R Z2161 u46 46),(R Z6398 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨Z1344,(R (R Z5603 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u110 Z2330 110),Z6746,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3352⟩,⟨⟨Z741,(R (R Z5006 u15 15) u114 114),Z741,Z741⟩,⟨(R (R Z1602 u91 91) u96 96),Z5712,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2662,(R Z7172 u64 64),Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5321 u91 91) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1970 110),Z6140,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u40 Z2878 40),Z7679,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4359 u91 91) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z5477 u91 91) u120 120),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2189,(R Z6491 u64 64),Z2189,Z2189⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z583 68),(R Z4566 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2409 48),(R Z6882 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3412⟩,⟨⟨Z758,(R (R (R Z5043 u15 15) u114 114) u120 120),Z758,Z758⟩,⟨Z1729,(R Z5750 u124 124),Z1729,Z1729⟩,⟨Z2691,(R Z7286 u64 64),Z2691,Z2691⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R (R Z4071 u15 15) u32 32) u96 96),Z88,Z88⟩,⟨Z1098,(R (R Z5351 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2028 u104 104),Z6226,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u121 Z2933 121),(R Z7767 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z332,(R (R Z4429 u32 32) u96 96),Z332,Z332⟩,⟨(R u121 Z1270 121),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6562,Z2234,Z2234⟩,Z3206⟩,⟨⟨(R u78 Z631 78),(R Z4696 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1498,Z1498⟩,⟨(R Z2449 u112 112),(R Z7015 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3469⟩,⟨⟨Z887,Z5104,Z887,Z887⟩,⟨Z1803,(R Z5813 u120 120),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z7412,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4216,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R Z5394 u124 124),Z1126,Z1126⟩,⟨(R u121 Z2112 121),Z6314,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,(R Z5583 u120 120),Z1315,Z1315⟩,⟨Z2270,Z6678,Z2270,Z2270⟩,Z3259⟩,⟨⟨(R u78 Z692 78),(R (R Z4975 u15 15) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),(R Z5677 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2584,Z7105,Z2584,Z2584⟩,Z3540⟩,⟨⟨Z938,(R Z5183 u120 120),Z938,Z938⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5923,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2751 117),(R Z7482 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z5248,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),Z6074,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R Z7617 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R Z5445 u91 91),Z1172,Z1172⟩,⟨(R u110 Z2167 110),Z6418,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4520,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1353,(R (R Z5607 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6763 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3359⟩,⟨⟨Z745,(R Z5012 u15 15),Z745,Z745⟩,⟨(R u1 Z1663 1),(R Z5721 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z7204,Z2667,Z2667⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z5332,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 Z1984 40),Z6162,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u57 Z2917 57),Z7695,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z4376,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1209,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1209,Z1209⟩,⟨Z2198,Z6501,Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5626 u32 32) u96 96) u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2418,Z6915,Z2418,Z2418⟩,Z3418⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5051 u15 15) u120 120) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1760,(R (R Z5776 u114 114) u124 124),Z1760,Z1760⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7319 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4080 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,(R Z5357 u114 114),Z1107,Z1107⟩,⟨(R u40 Z2033 40),Z6254,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2937 121),(R Z7795 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4435 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1282 u91 91),(R Z5528 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,Z6590,Z2238,Z2238⟩,(R Z3233 u64 64)⟩,⟨⟨Z641,(R Z4716 u120 120),Z641,Z641⟩,⟨Z1507,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1507,Z1507⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z7036 u64 64),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3489⟩,⟨⟨Z901,(R (R Z5118 u32 32) u96 96),Z901,Z901⟩,⟨Z1814,(R Z5835 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z7429,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4236,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,(R Z5408 u120 120),Z1130,Z1130⟩,⟨(R u121 Z2121 121),Z6338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4464 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R (R Z5589 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6688 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1548 u96 96),(R Z5684 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2623,(R Z7127 u64 64),Z2623,Z2623⟩,Z3566⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7510,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z5266,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1919,Z6110,Z1919,Z1919⟩,⟨(R u53 Z2822 53),Z7635,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4322 u91 91),Z228,Z228⟩,⟨Z1178,(R Z5456 u91 91),Z1178,Z1178⟩,⟨(R u110 Z2174 110),Z6442,(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u121 Z3039 121)⟩,⟨⟨Z541,(R Z4538 u120 120),Z541,Z541⟩,⟨Z1367,(R (R Z5612 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6828 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3376⟩,⟨⟨Z749,(R Z5021 u15 15),Z749,Z749⟩,⟨(R u65 Z1692 65),Z5731,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,(R Z7237 u64 64),Z2675,Z2675⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5342 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2018,Z6170,Z2018,Z2018⟩,⟨(R u57 Z2921 57),Z7724,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z317,(R Z4406 u120 120),Z317,Z317⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5509 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2213,Z6526,Z2213,Z2213⟩,Z3158⟩,⟨⟨Z618,(R Z4611 u124 124),Z618,Z618⟩,⟨Z1473,(R (R Z5630 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2441,(R Z6958 u64 64),Z2441,Z2441⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u114 114),(R (R Z5783 u120 120) u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2722 53),(R Z7352 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4138 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5361,Z1116,Z1116⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6274,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u121 Z2941 121),(R Z7817 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4440 u32 32) u96 96),Z387,Z387⟩,⟨Z1299,(R Z5538 u120 120),Z1299,Z1299⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,Z3243⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5652 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7066,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1818,(R (R Z5859 u114 114) u120 120),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7441,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4254 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R (R Z5425 u91 91) u114 114),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4468 u32 32) u96 96),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1335,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1335,Z1335⟩,⟨Z2295,(R Z6708 u64 64),Z2295,Z2295⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z733,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z733,Z733⟩,⟨Z1568,(R (R Z5695 u114 114) u124 124),Z1568,Z1568⟩,⟨Z2645,(R Z7144 u64 64),Z2645,Z2645⟩,Z3579⟩,⟨⟨(R Z969 u91 91),(R (R Z5235 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),Z5998,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7530 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5289 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z6126,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R Z7651 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R Z4334 u91 91),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1182,(R Z5464 u91 91),Z1182,Z1182⟩,⟨Z2178,Z6462,Z2178,Z2178⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z574 68),Z4546,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5616 u32 32) u96 96),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u48 Z2403 48),(R Z6847 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩,⟨⟨Z753,(R Z5028 u15 15),Z753,Z753⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨Z2681,(R Z7256 u64 64),Z2681,Z2681⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3963 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z5347 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2024 u104 104),Z6202,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2928 57),(R Z7740 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z327,(R (R Z4423 u32 32) u96 96),Z327,Z327⟩,⟨(R u57 Z1239 57),(R (R Z5513 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6538,Z2224,Z2224⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z626 78),(R Z4638 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1485,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1485,Z1485⟩,⟨Z2445,Z6990,Z2445,Z2445⟩,Z3441⟩,⟨⟨Z864,Z5083,Z864,Z864⟩,⟨Z1787,Z5794,Z1787,Z1787⟩,⟨(R u53 Z2727 53),(R Z7382 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R Z4202 u32 32) u96 96),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1120,(R Z5378 u120 120),Z1120,Z1120⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),(R Z7848 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4452 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1307,(R Z5562 u120 120),Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z6634,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3247⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1533,(R Z5660 u124 124),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩,⟨⟨Z924,(R Z5134 u120 120),Z924,Z924⟩,⟨(R u4 Z1828 4),(R (R Z5869 u120 120) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z7460 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3782⟩⟩,⟨⟨⟨Z175,Z4266,Z175,Z175⟩,⟨Z1157,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1157,Z1157⟩,⟨Z2140,Z6370,Z2140,Z2140⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z472 78),(R Z4502 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,(R (R Z5598 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2319 u46 46),Z6732,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3331⟩,⟨⟨Z737,(R Z4991 u15 15),Z737,Z737⟩,⟨Z1595,Z5700,Z1595,Z1595⟩,⟨Z2658,Z7165,Z2658,Z2658⟩,Z3586⟩,⟨⟨(R u4 Z978 4),(R (R Z5239 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z6022,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z7567,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z5245 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6062,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z7596 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4303 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1163,Z1163⟩,⟨(R Z2162 u46 46),Z6402,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4512,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1346,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨Z2347,(R Z6747 u64 64),Z2347,Z2347⟩,Z3353⟩,⟨⟨Z742,(R Z5007 u15 15),Z742,Z742⟩,⟨(R Z1603 u96 96),(R Z5714 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2663,Z7181,Z2663,Z2663⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R Z5323 u91 91) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1973 u104 104),Z6142,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2881 u64 64),(R Z7681 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z277,(R Z4362 u91 91),Z277,Z277⟩,⟨(R Z1205 u8 8),(R Z5479 u91 91),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2191,(R Z6492 u64 64),Z2191,Z2191⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z586 68),(R Z4567 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5622 u32 32) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2412,(R Z6883 u64 64),Z2412,Z2412⟩,Z3413⟩,⟨⟨(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),(R (R (R Z5044 u15 15) u114 114) u124 124),(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32)⟩,⟨Z1734,(R Z5757 u120 120),Z1734,Z1734⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7291 u64 64),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,Z5352,Z1103,Z1103⟩,⟨Z2029,(R Z6230 u64 64),Z2029,Z2029⟩,⟨(R u121 Z2934 121),(R Z7768 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4430 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6566 u64 64),Z2235,Z2235⟩,Z3211⟩,⟨⟨(R u78 Z633 78),(R Z4698 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,(R (R Z5645 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2450 u112 112),(R Z7021 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3470⟩,⟨⟨Z888,(R (R Z5115 u32 32) u96 96),Z888,Z888⟩,⟨Z1805,(R Z5814 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z7416,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4220,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R Z5403 u114 114),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z6318,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5584 u124 124),Z1316,Z1316⟩,⟨Z2272,Z6682,Z2272,Z2272⟩,Z3260⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1544,Z5678,Z1544,Z1544⟩,⟨Z2585,(R Z7106 u64 64),Z2585,Z2585⟩,Z3546⟩,⟨⟨Z940,(R Z5184 u124 124),Z940,Z940⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5958,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2752 117),(R Z7487 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z5258,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z6090,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R Z7626 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R (R Z5451 u91 91) u124 124),Z1174,Z1174⟩,⟨(R u110 Z2169 110),Z6422,(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u57 Z3015 57)⟩,⟨⟨Z526,Z4522,Z526,Z526⟩,⟨Z1358,(R (R Z5608 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6778 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3372⟩,⟨⟨Z746,(R (R Z5017 u15 15) u120 120),Z746,Z746⟩,⟨(R u1 Z1668 1),(R Z5722 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z7220,Z2668,Z2668⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5336 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z1986 40),Z6164,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u57 Z2918 57),(R Z7696 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z4379,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1211,(R (R Z5504 u91 91) u120 120),Z1211,Z1211⟩,⟨Z2207,Z6502,Z2207,Z2207⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4606 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5627 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2438,(R Z6916 u64 64),Z2438,Z2438⟩,Z3420⟩,⟨⟨Z811,(R (R Z5053 u15 15) u120 120),Z811,Z811⟩,⟨(R Z1761 u114 114),(R Z5779 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7330,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5358,Z1113,Z1113⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6256,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u121 Z2938 121),(R Z7796 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4436 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5530,Z1288,Z1288⟩,⟨Z2239,Z6594,Z2239,Z2239⟩,(R Z3234 u64 64)⟩,⟨⟨Z651,(R Z4720 u120 120),Z651,Z651⟩,⟨Z1509,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R u48 (R u40 Z2472 40) 48),Z7046,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3491⟩,⟨⟨Z911,(R (R Z5119 u32 32) u96 96),Z911,Z911⟩,⟨Z1815,Z5837,Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z7431,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4240 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z5409 u124 124),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4465 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R (R Z5590 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2292 u124 124),Z6702,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1553,Z5685,Z1553,Z1553⟩,⟨Z2634,Z7135,Z2634,Z2634⟩,Z3574⟩,⟨⟨Z966,(R Z5212 u91 91),Z966,Z966⟩,⟨(R u68 Z1854 68),Z5986,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z7511 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5268,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u117 Z2843 117),Z7641,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z4324 u91 91),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1179,(R (R Z5458 u91 91) u114 114),Z1179,Z1179⟩,⟨(R u110 Z2175 110),(R Z6446 u64 64),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R Z543 u91 91),(R Z4540 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1394,Z1394⟩,⟨(R (R u110 Z2395 110) u112 112),Z6831,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,Z3378⟩,⟨⟨Z750,(R (R Z5023 u15 15) u114 114),Z750,Z750⟩,⟨(R u65 Z1698 65),(R Z5738 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z7246,Z2677,Z2677⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z5343 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨(R u57 Z2922 57),(R Z7726 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z321,(R Z4410 u124 124),Z321,Z321⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5510 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2220,Z6528,Z2220,Z2220⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z619,(R Z4626 u114 114),Z619,Z619⟩,⟨Z1474,(R (R Z5631 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2442,Z6969,Z2442,Z2442⟩,Z3427⟩,⟨⟨(R u65 Z849 65),Z5076,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5785 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z7361 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4174 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1117,(R Z5369 u120 120),Z1117,Z1117⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6286,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u121 Z2942 121),(R Z7831 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R Z5553 u114 114),Z1300,Z1300⟩,⟨(R u48 Z2243 48),Z6622,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3244⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5655,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨Z917,(R (R Z5125 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5862 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z7442,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4262 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2131,Z6354,Z2131,Z2131⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4490 u114 114),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1336,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1336,Z1336⟩,⟨Z2308,(R Z6710 u64 64),Z2308,Z2308⟩,Z3319⟩,⟨⟨Z734,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z734,Z734⟩,⟨Z1571,(R Z5697 u114 114),Z1571,Z1571⟩,⟨Z2646,Z7147,Z2646,Z2646⟩,Z3581⟩,⟨⟨Z970,(R (R Z5236 u32 32) u96 96),Z970,Z970⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7545 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5290,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 Z1955 110),Z6130,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2847 117),(R Z7659 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4346 u91 91) u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R (R Z5470 u91 91) u124 124),Z1186,Z1186⟩,⟨(R u110 Z2180 110),Z6486,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z577 68),Z4548,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1419 u12 12) u32 32),(R (R Z5617 u32 32) u96 96),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R u48 Z2404 48),(R Z6862 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩,⟨⟨Z754,(R (R Z5032 u15 15) u120 120),Z754,Z754⟩,⟨Z1712,(R (R Z5747 u120 120) u124 124),Z1712,Z1712⟩,⟨Z2683,(R Z7264 u64 64),Z2683,Z2683⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4056 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1090,Z1090⟩,⟨(R Z2025 u104 104),Z6206,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2929 57),(R Z7747 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R (R Z4424 u32 32) u96 96),Z328,Z328⟩,⟨(R u57 Z1242 57),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6540,Z2225,Z2225⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z627 78),(R (R Z4678 u114 114) u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1495,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1495,Z1495⟩,⟨Z2446,(R Z6991 u64 64),Z2446,Z2446⟩,Z3443⟩,⟨⟨Z875,(R Z5085 u124 124),Z875,Z875⟩,⟨Z1788,Z5795,Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z7396 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4206,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z5379 u124 124),Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z7852 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R Z5563 u124 124),Z1310,Z1310⟩,⟨(R u48 Z2253 48),Z6642,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3256⟩,⟨⟨(R u78 Z689 78),(R (R Z4954 u15 15) u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1534 78),Z5661,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2576,Z7084,Z2576,Z2576⟩,Z3536⟩,⟨⟨Z928,(R Z5135 u124 124),Z928,Z928⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R Z5870 u120 120) u124 124),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2748 117),(R Z7467 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4268,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1158,Z1158⟩,⟨Z2151,Z6382,Z2151,Z2151⟩,(R u57 Z3001 57)⟩,⟨⟨Z476,(R Z4504 u124 124),Z476,Z476⟩,⟨Z1340,(R (R Z5599 u32 32) u96 96),Z1340,Z1340⟩,⟨(R Z2320 u46 46),Z6734,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3337⟩,⟨⟨Z738,(R Z4997 u15 15),Z738,Z738⟩,⟨Z1599,(R (R Z5702 u120 120) u124 124),Z1599,Z1599⟩,⟨Z2659,(R Z7166 u64 64),Z2659,Z2659⟩,Z3587⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),(R Z6026 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),Z7576,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R Z5246 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6066,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z7603,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4306,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1164,Z1164⟩,⟨(R u110 Z2163 110),Z6406,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4513,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1347,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1347,Z1347⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6757,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3355⟩,⟨⟨Z743,(R (R Z5008 u15 15) u120 120),Z743,Z743⟩,⟨(R (R Z1604 u91 91) u96 96),Z5715,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2665,(R Z7187 u64 64),Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z7686 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R (R Z4370 u32 32) u96 96),Z281,Z281⟩,⟨(R (R Z1207 u8 8) u32 32),(R Z5486 u91 91),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨Z2194,Z6494,Z2194,Z2194⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4576 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5623 u32 32) u96 96),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2413,Z6899,Z2413,Z2413⟩,Z3415⟩,⟨⟨(R u78 Z785 78),(R (R Z5047 u15 15) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7292 u64 64),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4074 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,Z5353,Z1104,Z1104⟩,⟨(R u40 Z2031 40),(R Z6232 u64 64),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z2935 121),(R Z7781 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4432 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z6568 u64 64),Z2236,Z2236⟩,Z3228⟩,⟨⟨(R u78 Z635 78),(R Z4699 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,(R (R Z5646 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z7030 u64 64),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3471⟩,⟨⟨Z892,(R (R Z5116 u32 32) u96 96),Z892,Z892⟩,⟨Z1808,(R Z5833 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z7421,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4224,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R Z5404 u114 114) u120 120),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6322,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4461 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R Z5587 u32 32) u96 96),Z1319,Z1319⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6685 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3261⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1545 78),(R Z5681 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z7117 u64 64),Z2613,Z2613⟩,Z3548⟩,⟨⟨Z942,(R (R Z5195 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1838 4),Z5970,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7488 u64 64),Z2753,Z2753⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5263,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z6098 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z7631 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,(R Z5454 u91 91),Z1176,Z1176⟩,⟨Z2171,Z6430,Z2171,Z2171⟩,(R u121 Z3036 121)⟩,⟨⟨Z532,(R Z4530 u114 114),Z532,Z532⟩,⟨Z1363,(R (R Z5609 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u110 (R u78 Z2392 78) 110),(R Z6792 u64 64),(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,Z3373⟩,⟨⟨Z747,(R (R Z5018 u15 15) u124 124),Z747,Z747⟩,⟨(R u1 Z1672 1),Z5724,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z7225,Z2671,Z2671⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,(R Z6166 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2919 57),Z7703,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4386,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R Z1229 u96 96),(R (R Z5505 u91 91) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2210,Z6506,Z2210,Z2210⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z595,(R Z4608 u120 120),Z595,Z595⟩,⟨Z1450,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1450,Z1450⟩,⟨Z2439,(R Z6931 u64 64),Z2439,Z2439⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R (R Z5054 u15 15) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u114 114),(R Z5780 u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7342 u64 64),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4106 u15 15) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5359 u120 120),Z1114,Z1114⟩,⟨(R u40 Z2042 40),Z6262,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2939 121),Z7801,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4438 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5534,Z1291,Z1291⟩,⟨Z2240,(R Z6600 u64 64),Z2240,Z2240⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z679 78),(R Z4722 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1518,Z1518⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7051,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3493⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1816,(R (R Z5854 u114 114) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R Z7433 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4242 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5412 u120 120) u124 124),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z6346 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z436,(R (R Z4466 u32 32) u96 96),Z436,Z436⟩,⟨Z1328,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1328,Z1328⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6705 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z699 78),(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,(R Z5693 u114 114),Z1564,Z1564⟩,⟨Z2635,(R Z7136 u64 64),Z2635,Z2635⟩,Z3575⟩,⟨⟨(R Z967 u91 91),(R (R Z5218 u91 91) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z5990,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7514,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5281 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z1928 40),Z6118,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2844 117),(R Z7642 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z4329 u91 91),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1180,(R Z5459 u91 91),Z1180,Z1180⟩,⟨Z2176,Z6450,Z2176,Z2176⟩,Z3072⟩,⟨⟨(R Z544 u91 91),(R Z4542 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1398,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,Z3380⟩,⟨⟨Z751,(R (R Z5025 u15 15) u120 120),Z751,Z751⟩,⟨(R u65 Z1700 65),(R (R Z5739 u114 114) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,(R Z7247 u64 64),Z2679,Z2679⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R (R Z5344 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2021,Z6182,Z2021,Z2021⟩,⟨(R u57 Z2926 57),(R Z7731 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z322,(R Z4411 u124 124),Z322,Z322⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5511 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2221,(R Z6529 u64 64),Z2221,Z2221⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4634 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1476,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1476,Z1476⟩,⟨Z2443,(R Z6970 u64 64),Z2443,Z2443⟩,Z3428⟩,⟨⟨(R u65 Z851 65),Z5077,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5792 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z7368,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4175 u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1118,Z5371,Z1118,Z1118⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7832 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5555 u120 120),Z1302,Z1302⟩,⟨Z2245,(R Z6626 u64 64),Z2245,Z2245⟩,Z3245⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4925 u15 15),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1531,(R Z5657 u114 114),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7079,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩,⟨⟨Z921,(R (R Z5126 u32 32) u96 96),Z921,Z921⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5864 u120 120),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2744 117),(R Z7443 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4263 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z465 u14 14),(R Z4498 u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1337,(R (R Z5596 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2316 u46 46),(R Z6712 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3321⟩,⟨⟨Z735,(R (R (R Z4989 u15 15) u32 32) u96 96),Z735,Z735⟩,⟨Z1593,(R Z5698 u120 120),Z1593,Z1593⟩,⟨Z2648,(R Z7151 u64 64),Z2648,Z2648⟩,Z3583⟩,⟨⟨(R u4 Z973 4),(R (R Z5237 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z7565 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 Z1967 110),Z6132,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2848 117),(R Z7666 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4354 u91 91) u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1189,(R Z5473 u91 91),Z1189,Z1189⟩,⟨Z2182,(R Z6489 u64 64),Z2182,Z2182⟩,(R Z3077 u64 64)⟩,⟨⟨(R u68 Z580 68),Z4557,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R (R Z5619 u32 32) u96 96) u114 114),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u48 Z2406 48),(R Z6868 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3386⟩,⟨⟨Z755,(R Z5035 u15 15),Z755,Z755⟩,⟨Z1720,(R Z5748 u120 120),Z1720,Z1720⟩,⟨Z2684,(R Z7271 u64 64),Z2684,Z2684⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1093,Z1093⟩,⟨(R Z2026 u104 104),Z6214,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2930 121),(R Z7753 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z329,(R (R Z4426 u32 32) u96 96),Z329,Z329⟩,⟨(R u57 Z1248 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,(R u110 Z3196 110)⟩,⟨⟨(R u78 Z628 78),(R (R Z4682 u114 114) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1496,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1496,Z1496⟩,⟨Z2447,(R Z7000 u64 64),Z2447,Z2447⟩,Z3445⟩,⟨⟨Z882,(R (R (R Z5089 u32 32) u91 91) u96 96),Z882,Z882⟩,⟨Z1799,(R (R Z5811 u120 120) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R Z7397 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4208,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,Z5382,Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6306,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨(R u48 Z2254 48),Z6646,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3257⟩,⟨⟨(R u78 Z690 78),(R (R Z4964 u15 15) u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1535,Z5662,Z1535,Z1535⟩,⟨Z2581,Z7087,Z2581,Z2581⟩,Z3538⟩,⟨⟨Z932,Z5146,Z932,Z932⟩,⟨(R u4 Z1833 4),(R Z5871 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z7473 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4290 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1160,Z1160⟩,⟨(R Z2157 u46 46),Z6390,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z485 78),Z4505,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1342,(R (R Z5600 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u110 Z2323 110),Z6740,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3341⟩,⟨⟨Z739,(R (R Z4999 u15 15) u124 124),Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5704 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2660,Z7170,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R u4 Z982 4),(R (R Z5242 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R Z6028 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7577 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z5247,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z6070,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7604 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4314 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨Z2164,Z6410,Z2164,Z2164⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z517 u12 12),Z4518,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1349,(R (R Z5606 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u110 Z2382 110),Z6762,(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3357⟩,⟨⟨Z744,(R Z5010 u15 15),Z744,Z744⟩,⟨Z1659,Z5717,Z1659,Z1659⟩,⟨Z2666,(R Z7201 u64 64),Z2666,Z2666⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z5329,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 Z1982 40),Z6158,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u57 Z2916 57),(R Z7687 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4374,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R (R Z5495 u91 91) u114 114) u120 120),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨Z2196,Z6497,Z2196,Z2196⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z4579 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5624 u32 32) u96 96),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2415,(R Z6900 u64 64),Z2415,Z2415⟩,Z3417⟩,⟨⟨(R u78 Z786 78),(R (R Z5048 u15 15) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1738,(R Z5764 u120 120),Z1738,Z1738⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7306 u64 64),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4078 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z5354,Z1105,Z1105⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6234,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u121 Z2936 121),(R Z7790 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4434 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5521,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6570,Z2237,Z2237⟩,(R Z3232 u64 64)⟩,⟨⟨Z637,(R Z4714 u120 120),Z637,Z637⟩,⟨Z1505,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1505,Z1505⟩,⟨(R u48 Z2461 48),(R Z7035 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3472⟩,⟨⟨Z895,(R (R Z5117 u32 32) u96 96),Z895,Z895⟩,⟨Z1813,(R Z5834 u120 120),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7422 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4232 u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z5405 u114 114) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6330,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4462 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5588 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2290 u112 112),(R Z6686 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3263⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4981 u15 15) u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1546 78),(R Z5683 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2621,Z7126,Z2621,Z2621⟩,Z3550⟩,⟨⟨Z956,(R Z5204 u120 120),Z956,Z956⟩,⟨(R u68 Z1848 68),Z5974,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7501,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z5264 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R Z6100 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z7632 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R (R (R Z4320 u32 32) u91 91) u96 96),Z225,Z225⟩,⟨Z1177,(R Z5455 u91 91),Z1177,Z1177⟩,⟨(R u110 Z2173 110),Z6438,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z540 u91 91),Z4536,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1364,Z1364⟩,⟨(R u110 (R u78 Z2393 78) 110),(R Z6805 u64 64),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3375⟩,⟨⟨Z748,(R Z5019 u15 15),Z748,Z748⟩,⟨(R u65 Z1689 65),Z5730,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R Z7226 u64 64),Z2673,Z2673⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u117 Z1067 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2014,(R Z6168 u64 64),Z2014,Z2014⟩,⟨(R u57 Z2920 57),(R Z7704 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z316,(R Z4398 u114 114),Z316,Z316⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5506 u91 91) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2212,Z6514,Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z599,(R Z4610 u124 124),Z599,Z599⟩,⟨Z1469,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1469,Z1469⟩,⟨Z2440,(R Z6945 u64 64),Z2440,Z2440⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R (R Z5060 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u114 114),Z5781,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2721 53),Z7351,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4108 u15 15) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z5360 u124 124),Z1115,Z1115⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6266,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u121 Z2940 121),(R Z7816 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4439 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1294,(R Z5536 u114 114),Z1294,Z1294⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,Z3237⟩,⟨⟨(R u78 Z681 78),(R Z4727 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5123 u32 32) u96 96) u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1817,(R Z5856 u114 114),Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4248,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1136,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1136,Z1136⟩,⟨(R u121 Z2126 121),(R Z6348 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z440,(R (R Z4467 u32 32) u96 96),Z440,Z440⟩,⟨Z1329,(R (R Z5593 u32 32) u96 96),Z1329,Z1329⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6706 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z732,(R (R (R Z4986 u15 15) u32 32) u96 96),Z732,Z732⟩,⟨Z1566,(R (R Z5694 u114 114) u120 120),Z1566,Z1566⟩,⟨Z2636,Z7143,Z2636,Z2636⟩,Z3577⟩,⟨⟨(R Z968 u91 91),(R (R Z5222 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z5992,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z7520,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z5283,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z1937 40),Z6122,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2845 117),Z7643,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4333 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1181,(R (R Z5460 u91 91) u120 120),Z1181,Z1181⟩,⟨Z2177,Z6454,Z2177,Z2177⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z545 u91 91),(R Z4543 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1403,(R (R Z5615 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u48 Z2402 48),(R Z6838 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3382⟩,⟨⟨Z752,(R (R Z5026 u15 15) u124 124),Z752,Z752⟩,⟨(R u65 Z1703 65),(R Z5742 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z7255,Z2680,Z2680⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3915 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1087,Z1087⟩,⟨Z2023,Z6196,Z2023,Z2023⟩,⟨(R u57 Z2927 57),(R Z7732 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,(R (R Z4422 u32 32) u96 96),Z323,Z323⟩,⟨Z1235,(R (R Z5512 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2222,(R Z6530 u64 64),Z2222,Z2222⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4636 u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1479,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1479,Z1479⟩,⟨Z2444,(R Z6981 u64 64),Z2444,Z2444⟩,Z3430⟩,⟨⟨Z859,Z5078,Z859,Z859⟩,⟨Z1782,(R Z5793 u124 124),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z7376 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4179 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,Z5374,Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7847 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4450 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1305,Z5557,Z1305,Z1305⟩,⟨(R u48 Z2247 48),(R Z6628 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3246⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u78 Z1532 78),Z5658,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7080,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨Z922,(R Z5132 u114 114),Z922,Z922⟩,⟨(R u4 Z1827 4),(R Z5866 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7452 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4264 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1156,Z1156⟩,⟨Z2138,Z6362,Z2138,Z2138⟩,Z2999⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R Z4500 u120 120),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨Z1338,(R (R Z5597 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2318 u46 46),(R Z6730 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3323⟩,⟨⟨Z736,(R (R (R Z4990 u15 15) u32 32) u96 96),Z736,Z736⟩,⟨Z1594,(R Z5699 u124 124),Z1594,Z1594⟩,⟨Z2649,(R Z7157 u64 64),Z2649,Z2649⟩,Z3585⟩,⟨⟨(R u4 Z976 4),(R (R Z5238 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6018,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R Z7566 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z5319 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1968 110),Z6138,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u40 Z2869 40),(R Z7672 u64 64),(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4358 u91 91) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1195,(R (R Z5475 u91 91) u114 114),Z1195,Z1195⟩,⟨Z2186,(R Z6490 u64 64),Z2186,Z2186⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4559,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2407 48),(R Z6877 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3390⟩,⟨⟨Z757,(R (R Z5042 u15 15) u114 114),Z757,Z757⟩,⟨Z1726,(R Z5749 u120 120),Z1726,Z1726⟩,⟨Z2689,(R Z7277 u64 64),Z2689,Z2689⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1094,(R (R Z5350 u32 32) u96 96),Z1094,Z1094⟩,⟨(R Z2027 u104 104),Z6222,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u121 Z2932 121),(R Z7762 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R (R Z4428 u32 32) u96 96),Z330,Z330⟩,⟨(R u121 Z1268 121),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6558,Z2233,Z2233⟩,(R u110 Z3200 110)⟩,⟨⟨(R u78 Z629 78),(R (R Z4683 u114 114) u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1497,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1497,Z1497⟩,⟨(R Z2448 u112 112),Z7007,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3446⟩,⟨⟨Z885,(R (R Z5102 u32 32) u96 96),Z885,Z885⟩,⟨Z1802,(R Z5812 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2731 53),(R Z7410 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4212,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R Z5386 u120 120),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6310,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,(R Z5582 u120 120),Z1312,Z1312⟩,⟨(R u48 Z2259 48),(R Z6650 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3258⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1536 78),Z5667,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,Z7093,Z2582,Z2582⟩,Z3539⟩,⟨⟨Z935,(R Z5153 u120 120),Z935,Z935⟩,⟨(R u4 Z1834 4),Z5895,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z7481,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4291 u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1161,Z1161⟩,⟨(R Z2159 u46 46),Z6394,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3003 57)⟩,⟨⟨Z490,Z4506,Z490,Z490⟩,⟨Z1343,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1343,Z1343⟩,⟨(R u110 Z2325 110),Z6743,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3351⟩,⟨⟨Z740,(R Z5002 u15 15),Z740,Z740⟩,⟨(R (R Z1601 u91 91) u96 96),Z5708,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2661,(R Z7171 u64 64),Z2661,Z2661⟩,Z3591⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z6038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,Z7586,Z2806,Z2806⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26368 ok26368)
