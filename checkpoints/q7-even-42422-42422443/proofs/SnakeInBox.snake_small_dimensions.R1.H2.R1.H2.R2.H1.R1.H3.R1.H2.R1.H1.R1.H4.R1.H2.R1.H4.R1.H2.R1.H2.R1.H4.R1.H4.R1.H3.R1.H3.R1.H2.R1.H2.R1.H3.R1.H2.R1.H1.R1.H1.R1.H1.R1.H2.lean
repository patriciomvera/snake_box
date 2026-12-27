import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646432870407) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 927837188266770478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 1022405085873045518) (lf 1728707) (lf 1728707)) (node (lf 2072701) (lf 1153049058291286042) (lf 2072701) (lf 2072701))) (node (node (lf 9961593089371192508422) (lf 117658348077100) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94300641405253634983526424) (lf 126451891093556) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976598687) (lf 140754334122032) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162391) (lf 90166127951908) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952621706) (lf 1135026963469008986) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1441185969645944864) (lf 7896134307331279798330) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421)) (node (lf 3359055) (lf 1044957171152650288) (lf 3359055) (lf 3359055))) (node (node (lf 88858040197222780681601030) (lf 1026932871938015276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 113257751642190) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 1153029266276384782) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3473789) (lf 1153035866970128452) (lf 3473789) (lf 3473789)))) (node (node (node (lf 565253) (lf 102263642062906) (lf 565253) (lf 565253)) (node (lf 3288719405) (lf 117653515976756) (lf 3288719405) (lf 3288719405)) (node (lf 12618104419557713788950) (lf 1022431474689376278) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141374) (lf 8560081971703559094304) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3288473615) (lf 113260301500468) (lf 3288473615) (lf 3288473615)) (node (lf 9224227824150620029082) (lf 1135009369000722486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 1044959920737026108) (lf 827491) (lf 827491)) (node (lf 3391789) (lf 140748628885542) (lf 3391789) (lf 3391789))) (node (node (lf 105014166282383) (lf 95661001654316) (lf 105014166282383) (lf 105014166282383)) (node (lf 13758931139) (lf 981886981401952314) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 855760899175546892) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 140750239547448) (lf 3539291) (lf 3539291))) (node (node (lf 3825541157) (lf 1135024762163740716) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697860) (lf 1026940569324912730) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219)) (node (lf 10603626501) (lf 1153040265822011472) (lf 10603626501) (lf 10603626501)))) (node (node (node (lf 1187975) (lf 1135020364855738446) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 1135009369000722484) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1022425977802244128) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 855771896305139744) (lf 17249059068) (lf 17249059068))) (node (node (lf 14027202705) (lf 138549069316150) (lf 14027202705) (lf 14027202705)) (node (lf 16912982202) (lf 117655261069366) (lf 16912982202) (lf 16912982202)) (node (lf 9003056068993060733092) (lf 124809469542470) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 972874282441310256) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843072142) (lf 113254932578348) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023109831) (lf 8043708269816829296716) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 140752387670028) (lf 8389501029) (lf 8389501029)) (node (lf 3178857) (lf 127558247841848) (lf 3178857) (lf 3178857))) (node (node (lf 3020251147) (lf 138546787516460) (lf 3020251147) (lf 3020251147)) (node (lf 131406606508239) (lf 9371981942711529554020) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389566517) (lf 792716003963699222) (lf 8389566517) (lf 8389566517)) (node (lf 139648581034110) (lf 140753059430504) (lf 139648581034110) (lf 139648581034110)))) (node (node (node (lf 11476787339) (lf 125353386246244) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930775) (lf 981902372551442484) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126021967331868874) (lf 140752723410980) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211529) (lf 999917875270189088) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 1035940075085283404) (lf 3825475609) (lf 3825475609)) (node (lf 105015844126878) (lf 1144040757645852726) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243913) (lf 127558584352872) (lf 62129454243913) (lf 62129454243913)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 8053506092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1035940072535146572) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1153011674090078222) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 1153049060572987452) (lf 3424627) (lf 3424627))) (node (node (lf 33538393350157) (lf 1144009971319881774) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965261) (lf 1022399588180606988) (lf 7583965261) (lf 7583965261)) (node (lf 17114783975) (lf 1153040261929697302) (lf 17114783975) (lf 17114783975)) (lf 918829990555516974)))) (node (node (node (node (lf 155659) (lf 119855827861558) (lf 155659) (lf 155659)) (node (lf 105015240155303) (lf 981880383795314734) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 124804099670030) (lf 14564352197) (lf 14564352197)) (node (lf 14020088513050675216444) (lf 8560027928508030550048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 113810124972175) (lf 10604118060) (lf 113810124972175) (lf 113810124972175)) (node (lf 94905178124558541550665754) (lf 139646433361972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1004422578034032798) (lf 118753900298296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 1153024869706203172) (lf 3293463) (lf 3293463))) (node (node (lf 1548443) (lf 125354929750116) (lf 1548443) (lf 1548443)) (node (lf 4765294659) (lf 927843785336537146) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 6493992581253686394892) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 936852081955274808) (lf 3244369) (lf 3244369))) (node (node (lf 127005338427555) (lf 1144026463994478636) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140421) (lf 9372081009808703979598) (lf 51132727140421) (lf 51132727140421)) (node (lf 958515) (lf 8560226076996030562318) (lf 958515) (lf 958515)) (node (lf 3383707) (lf 1153049061109858372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1026932874287022156) (lf 319495) (lf 319495)) (node (lf 3288702993) (lf 7516635188) (lf 3288702993) (lf 3288702993)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953151) (lf 882793492458700832) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5435957261) (lf 10604183604) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 1026932871938015286) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 972881979761164350) (lf 1876195) (lf 1876195)) (node (lf 3408175) (lf 999903582021468198) (lf 3408175) (lf 3408175))) (node (node (lf 122606218076311) (lf 927837185984806956) (lf 122606218076311) (lf 122606218076311)) (node (lf 125358017388738) (lf 1026922977675739194) (lf 125358017388738) (lf 125358017388738)) (node (lf 1958091) (lf 1044912086343680012) (lf 1958091) (lf 1958091)) (node (lf 3440993) (lf 140750776483896) (lf 3440993) (lf 3440993))) (node (node (lf 7046897705) (lf 119854821228588) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 1035947768579670106) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603)) (node (lf 10603642887) (lf 1044957173300133968) (lf 10603642887) (lf 10603642887)))) (node (node (node (lf 1138699) (lf 1035945571099918422) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 981896874993221684) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601495359512) (lf 124809469231136) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 7305793446681575456800) (lf 3162371) (lf 3162371))) (node (node (lf 3422773267) (lf 963872585442574394) (lf 3422773267) (lf 3422773267)) (node (lf 8523341883) (lf 119854284357686) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 124808529150032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 140749299974192) (lf 3359035) (lf 3359035))) (node (node (lf 270353) (lf 7516618796) (lf 270353) (lf 270353)) (node (lf 1035945575865442438) (lf 963882477960216652) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315497005) (lf 6493929531958414721038) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 1153025970828460092) (lf 3457387) (lf 3457387))) (node (node (lf 3959775267) (lf 95661135921198) (lf 3959775267) (lf 3959775267)) (node (lf 122609439662223) (lf 1135032458745413732) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007269) (lf 82469546557462) (lf 2007269) (lf 2007269)) (lf 112159246352428))) (node (node (node (lf 7453250302387237781643) (lf 1135033558995271782) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1135024762163740724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 124805710577702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 1044923081460252704) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 1144026466142371916) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228358201) (lf 138546787582006) (lf 4228358201) (lf 4228358201)) (node (lf 62129454227497) (lf 140753059471464) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293509) (lf 1153030368069730352) (lf 3293509) (lf 3293509))) (node (node (lf 55528894341157) (lf 927843783054671916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214667) (lf 1144026463994773580) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 7010555459613533536270) (lf 16040911055) (lf 16040911055)) (node (lf 3408249) (lf 999913479236878398) (lf 3408249) (lf 3408249))) (node (node (lf 90673421238059478307651596) (lf 8043618181331607306286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858316945) (lf 1022408384273760268) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466164280) (lf 7674566195271317061658) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1035923580867362862)))) (node (node (node (node (lf 1335431) (lf 138547525812278) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1035923579323858990) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777861) (lf 1022435872199081998) (lf 1777861) (lf 1777861)) (node (lf 1153060609606975724) (lf 792721499105919008) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 113811198828687) (lf 95668115259438) (lf 113811198828687) (lf 113811198828687)) (node (lf 105016045559987) (lf 918836583665713206) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241853521) (lf 17180680248) (lf 6241853521) (lf 6241853521)) (node (lf 3244315) (lf 792724797640802342) (lf 3244315) (lf 3244315))) (node (node (lf 12684894349) (lf 126454441377894) (lf 12684894349) (lf 12684894349)) (node (lf 13624729795) (lf 8412679170193105797178) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 6936768482219049484300) (lf 909355) (lf 909355)) (node (lf 3473751) (lf 140750105313336) (lf 3473751) (lf 3473751))) (node (node (lf 1035923583082487942) (lf 113257751363628) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59929625468941) (lf 1026938370838528086) (lf 59929625468941) (lf 59929625468941)) (node (lf 811091) (lf 1153040261392826382) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 1153040265150922822) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 1135019265344110668) (lf 1368199) (lf 1368199)) (node (lf 91882494582086001678942224) (lf 918836583665713204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 124804905271322) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 1044923081459957792) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9731956877) (lf 112160789856310) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504365) (lf 1144026463994478646) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 1022431477776384068) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 1153035864956862502) (lf 3260721) (lf 3260721))) (node (node (lf 105014031999119) (lf 1035923578652311596) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630151012419) (lf 9298194943326812946490) (lf 56630151012419) (lf 56630151012419)) (node (lf 2056395) (lf 855760901188861964) (lf 2056395) (lf 2056395)) (node (lf 3391845) (lf 1044949469739221048) (lf 3391845) (lf 3391845))) (node (node (lf 11879653541) (lf 125351842578476) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 1135026961187209306) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 1153009475603660822) (lf 1859763) (lf 1859763)) (node (lf 113260301967438) (lf 1044953867785830488) (lf 113260301967438) (lf 113260301967438)))) (node (node (node (lf 5033271307) (lf 117656804851798) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 1135019264605519924) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398212635) (lf 1022408385884373028) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 1153029267484344352) (lf 3326211) (lf 3326211))) (node (node (lf 10256777027746147745798) (lf 102265185501242) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576148527) (lf 1035953265466703926) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 140752723771472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 846773493143404592) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 102258474139692) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 8486484170782192386124) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 6493974567954688507918) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 936852082760745020) (lf 3408241) (lf 3408241))) (node (node (lf 11745452171) (lf 95665565106222) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 1144040757645934694) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 7674701301061115166742) (lf 8121147479) (lf 8121147479)) (lf 119855827861548))) (node (node (node (lf 9887797121270128132100) (lf 139647037456496) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825655849) (lf 119854821228596) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 1022420481317765168) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 1153049058693939232) (lf 3260685) (lf 3260685))) (node (node (lf 10671579275) (lf 113260301844558) (lf 10671579275) (lf 10671579275)) (node (lf 4228325409) (lf 7896125300132025040954) (lf 4228325409) (lf 4228325409)) (node (lf 108807456308923179341512744) (lf 1152999579327774732) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 8560226095687728234544) (lf 3227975) (lf 3227975))) (node (node (lf 11275640994) (lf 1035930175722176556) (lf 11275640994) (lf 11275640994)) (node (lf 14698520779) (lf 963883577471844430) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 8560081961807954444302) (lf 16040714415) (lf 16040714415)) (node (lf 3506553) (lf 999917877283455038) (lf 3506553) (lf 3506553))) (node (node (lf 26941189349415) (lf 837765196256067630) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027423888) (lf 1022424876948422668) (lf 14027423888) (lf 14027423888)) (node (lf 1024123) (lf 936833390257569818) (lf 1024123) (lf 1024123)) (lf 9060139060)))) (node (node (node (node (lf 1597603) (lf 1035930175722176519) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651726) (lf 1144009971320422446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 140752723230734) (lf 1761367) (lf 1761367)) (node (lf 1139548161054703804) (lf 7674638256163890004000) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7600842271574581174406) (lf 95668115734574) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916399648923) (lf 1026922976333217846) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520221225040) (lf 1022425979681292348) (lf 193520221225040) (lf 193520221225040)) (node (lf 3309861) (lf 855775192826708006) (lf 3309861) (lf 3309861))) (node (node (lf 122606352326811) (lf 139648580960368) (lf 122606352326811) (lf 122606352326811)) (node (lf 42336097181763) (lf 9298122885732774887482) (lf 42336097181763) (lf 42336097181763)) (node (lf 109412288176133264657432618) (lf 7969786150348663422988) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 972881979022753848) (lf 3391835) (lf 3391835))) (node (node (lf 3288670247) (lf 1026938369496236076) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1135024762163953750) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 140752387686414) (lf 2023669) (lf 2023669)) (node (lf 10603560965) (lf 140752388145222) (lf 10603560965) (lf 10603560965)))) (node (node (node (lf 335889) (lf 113257214492677) (lf 335889) (lf 335889)) (node (lf 11879694480) (lf 1026922976333217844) (lf 11879694480) (lf 11879694480)) (node (lf 9076798002144061571222) (lf 87967574458400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099197104318) (lf 1153024869437767712) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879456909) (lf 125354929586230) (lf 11879456909) (lf 11879456909)) (node (lf 8389107765) (lf 113257751363638) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 140752723673156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 846773490995888176) (lf 3424565) (lf 3424565))) (node (node (lf 7010483411371519295630) (lf 1144009971319816236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 1144016568390123578) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 1153035863212032012) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 1044953867785797688) (lf 3408231) (lf 3408231))) (node (node (lf 1400875) (lf 126451354222636) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 9372081016405773746266) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389599349) (lf 792716001547780118) (lf 8389599349) (lf 8389599349)) (node (lf 126454441500774) (lf 1153049062452035672) (lf 126454441500774) (lf 126454441500774)))) (node (node (node (lf 10403029131) (lf 119855828107354) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950764785700) (lf 1026933971449659444) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 104576584816600607743361050) (lf 1022425978070679588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 936836689597956128) (lf 3514795) (lf 3514795))) (node (node (lf 117658348609670) (lf 927853684028194892) (lf 117658348609670) (lf 117658348609670)) (node (lf 105015911243935) (lf 1144039658134208566) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 1044959922616074328) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 855780692398161968) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 119852807667756) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 1026932872743518284) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 7969714093854136991758) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 1153040264479834172) (lf 3506545) (lf 3506545))) (node (node (lf 26941055131661) (lf 963865983540707374) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 139646433427568) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 1153030366324899862) (lf 8523800631) (lf 8523800631)) (lf 138547525812268))) (node (node (node (lf 13758505101) (lf 10603642924) (lf 13758505101) (lf 13758505101)) (node (lf 8120639541) (lf 125352379449396) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612367) (lf 124806381666352) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211535) (lf 1153018272636338212) (lf 3211535) (lf 3211535))) (node (node (lf 14698111115) (lf 117658348355670) (lf 14698111115) (lf 14698111115)) (node (lf 4094042145) (lf 918836586081779770) (lf 4094042145) (lf 4094042145)) (node (lf 128108541542568) (lf 6051252709085342334988) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391821) (lf 1153040263674527792) (lf 3391821) (lf 3391821))) (node (node (lf 15302197413) (lf 1144016568389681196) (lf 15302197413) (lf 15302197413)) (node (lf 13893197963) (lf 1026933972792016974) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 122055320600590) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375485) (lf 1153049060707205182) (lf 3375485) (lf 3375485))) (node (node (lf 34637770743823) (lf 7896125293534955274286) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 124803965747212) (lf 6107586627) (lf 6107586627)) (node (lf 2072827) (lf 999913476820959258) (lf 2072827) (lf 2072827)) (lf 125351036878853))))) (node (node (node (node (node (lf 155653) (lf 102263641554998) (lf 155653) (lf 155653)) (node (lf 91277957943849737030778894) (lf 8043744282121173909550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 1022407284896333838) (lf 14698602707) (lf 14698602707)) (node (lf 68727329366109) (lf 738678303577374752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 81605370723237347941498886) (lf 119857371365420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1531963) (lf 1144040757645852724) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 124807186710584) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211543) (lf 1044925280483213348) (lf 3211543) (lf 3211543))) (node (node (lf 1319067) (lf 1144034162723766362) (lf 1319067) (lf 1319067)) (node (lf 1441185969377509408) (lf 8043708259921224646714) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 893027) (lf 720652912367501324) (lf 893027) (lf 893027)) (node (lf 3408207) (lf 140752387964976) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120682653817520134) (lf 112157702848556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1135020364117442638) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 1153030365788028942) (lf 974965) (lf 974965)) (node (lf 3506557) (lf 1044942872669552708) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 1135009369739460666) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 119852807667764) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1022435872735952918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884832075838) (lf 1153018272367902752) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5435957263) (lf 117658348077108) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150619963546) (lf 1144016568389681206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 140754334220348) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 1153024869840420902) (lf 3440941) (lf 3440941))) (node (node (lf 122606352326799) (lf 95661135872044) (lf 122606352326799) (lf 122606352326799)) (node (lf 125907840311491) (lf 9298140900131284402234) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 936825693676175372) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 936856480001851448) (lf 3318163) (lf 3318163))) (node (node (lf 7046766629) (lf 1144031961552699436) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 1026940569861783642) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056439) (lf 720658407509721110) (lf 2056439) (lf 2056439)) (node (lf 10603626503) (lf 122059750080592) (lf 10603626503) (lf 10603626503)))) (node (node (node (lf 1384583) (lf 1144027564110495822) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1144016568389681204) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 1022431475360464928) (lf 5973401673) (lf 5973401673)) (node (lf 17249059068) (lf 999903581618815008) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812127763) (lf 139648580960310) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 117655797940278) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 1044959921408114758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 96763197718576) (lf 3473719) (lf 3473719))) (node (node (lf 8191210140077751713934) (lf 117653515960364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963883583311200390) (lf 8412643151291691417676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693613) (lf 1153049057351761932) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 17181687864) (lf 3309929) (lf 3309929))) (node (node (lf 3154468899) (lf 139646433361964) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945487) (lf 125352379547748) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852564533) (lf 8560081966206000955414) (lf 7852564533) (lf 7852564533)) (lf 95666571690028))) (node (node (node (lf 13624270987) (lf 1135032459483644004) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1026938369496236084) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 1022413883576811558) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227913) (lf 8560262115688654241824) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 112160790151244) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044462) (lf 8053981238) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243881) (lf 17181687907) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424579) (lf 882802290162434096) (lf 3424579) (lf 3424579))) (node (node (lf 1351717) (lf 138546787041324) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 9298194953222417596492) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 7305658328797149446158) (lf 8523735087) (lf 8523735087)) (node (lf 3539315) (lf 1153030369009254462) (lf 3539315) (lf 3539315))) (node (node (lf 33538124849165) (lf 7527109347266800336942) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1022401787203895308) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783959) (lf 140747555438614) (lf 17114783959) (lf 17114783959)) (lf 927837189810274350)))) (node (node (node (node (lf 548875) (lf 126452897726518) (lf 548875) (lf 548875)) (node (lf 97318524477583) (lf 981880384332185646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777875) (lf 1022424877082640398) (lf 1777875) (lf 1777875)) (node (lf 14020088513050138345532) (lf 747685502832132128) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 96217938911371) (lf 10604183596) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558541550600218) (lf 138546787582004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144036915530088606) (lf 124809065988152) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))) (node (node (lf 12684845197) (lf 1135032461027147876) (lf 12684845197) (lf 12684845197)) (node (lf 97322144410151951708749891) (lf 927843785873408058) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909411) (lf 7231862344203410636812) (lf 909411) (lf 909411)) (node (lf 3359063) (lf 103360267518008) (lf 3359063) (lf 3359063))) (node (node (lf 783718705347707014) (lf 981897974504865836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 8412697199984778100822) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1153035863346249742) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 999913479773749318) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 1035940073541779532) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 8053506100) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 1022405086678351898) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358887647) (lf 936836688792453152) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288604689) (lf 138549069316148) (lf 3288604689) (lf 3288604689)) (node (lf 4094124085) (lf 112157702848566) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 124807321190462) (lf 1892579) (lf 1892579)) (node (lf 3440943) (lf 1153025969352065062) (lf 3440943) (lf 3440943))) (node (node (lf 105014032031887) (lf 963865983540641836) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 140746884055052) (lf 1958059) (lf 1958059)) (node (lf 3490145) (lf 972891874627551288) (lf 3490145) (lf 3490145))) (node (node (lf 11342766245) (lf 1135026961187029036) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1035947769116541018) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 720658409925640214) (lf 2056419) (lf 2056419)) (node (lf 10604306486) (lf 140752388227152) (lf 10604306486) (lf 10604306486)))) (node (node (node (lf 1006739467) (lf 117655261069317) (lf 1006739467) (lf 1006739467)) (node (lf 3959840787) (lf 1026932871938015284) (lf 3959840787) (lf 3959840787)) (node (lf 1777878) (lf 1044959918857977888) (lf 1777878) (lf 1777878)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 981886983952089146) (lf 5570256915) (lf 5570256915)) (node (lf 4228309039) (lf 119854821228598) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798886) (lf 122059750137936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 7010609521500759752752) (lf 3391803) (lf 3391803))) (node (node (lf 10805829777) (lf 8053489708) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 963882478497087564) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 999881590177972238) (lf 16980484325) (lf 16980484325)) (node (lf 3506539) (lf 7674728343549600366652) (lf 3506539) (lf 3506539))) (node (node (lf 3959775243) (lf 837765192095268910) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125297862) (lf 1144039658134372452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1044917583901818902) (lf 2023543) (lf 2023543)) (lf 113258757996588))) (node (node (node (lf 1155085) (lf 8053981189) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 1144031961552699444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869901) (lf 1044959919260631078) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 140748226527264) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707979) (lf 963883580558852174) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228358193) (lf 139646433427510) (lf 4228358193) (lf 4228358193)) (node (lf 66527500738633) (lf 5903597691702104670220) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 7969930285327948841008) (lf 3342661) (lf 3342661))) (node (node (lf 88253503491431971867082756) (lf 963872580610506796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521091) (lf 1135019264605880396) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 7969786151448175050766) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 8560226103384309628990) (lf 3424633) (lf 3424633))) (node (node (lf 90673421238057828838834188) (lf 8412553062806469427246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027440332) (lf 1022413881831981068) (lf 14027440332) (lf 14027440332)) (node (lf 13872496543863466033208) (lf 8560009910810986151962) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 95666572230702)))) (node (node (node (node (lf 1597575) (lf 927843786880041018) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 95665565597742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2007257) (lf 124804099964942) (lf 2007257) (lf 2007257)) (node (lf 9445872513900345131196) (lf 6936768493214165762080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6420178585566483398790) (lf 837765198806204462) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105016045559979) (lf 927843783054671926) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241853473) (lf 17180876856) (lf 6241853473) (lf 6241853473)) (node (lf 3277083) (lf 7010555472807673069606) (lf 3277083) (lf 3277083))) (node (node (lf 1548429) (lf 1135033560538775654) (lf 1548429) (lf 1548429)) (node (lf 14161600707) (lf 8486466146488078221370) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 7010555458514021908492) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 882809985133166648) (lf 3490135) (lf 3490135))) (node (node (lf 1035923583015338118) (lf 1135020364117164076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1035945569556414550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 122055320895502) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 122059078991942) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 963883579015348302) (lf 1630343) (lf 1630343)) (node (lf 97318457376912) (lf 927843783054671924) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415255) (lf 1022407286104293408) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 140748226232352) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805715087) (lf 113260301500470) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860085) (lf 1026933971449659446) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745951333) (lf 124807723843652) (lf 64328745951333) (lf 64328745951333)) (node (lf 3309873) (lf 1153040263003439142) (lf 3309873) (lf 3309873))) (node (node (lf 122606218043535) (lf 95665028186156) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 9371981919621785370682) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7674728317161321299980) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 140751447654456) (lf 3424613) (lf 3424613))) (node (node (lf 15637749925) (lf 125352379449388) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 1144034160576168026) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691)) (node (lf 117658348478550) (lf 140751984623704) (lf 117658348478550) (lf 117658348478550)))) (node (node (node (lf 1812062219) (lf 1135024762902249558) (lf 1812062219) (lf 1812062219)) (node (lf 11363464596172608782372) (lf 1144026463994478644) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12765696388745191374922) (lf 124805576065060) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3416479) (lf 7674737335355692335136) (lf 3416479) (lf 3416479))) (node (node (lf 10256777044238889312262) (lf 102265185566778) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216705591) (lf 125351842578486) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 124809066020952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 999902483180912688) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 112155286749228) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 981896876469731404) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 720654009463209998) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 999913479102660668) (lf 3441009) (lf 3441009))) (node (node (lf 12550758563) (lf 837765192095285294) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125265038) (lf 1135033558257041510) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 855766398747000854) (lf 8121147447) (lf 8121147447)) (lf 125353386082348))) (node (node (node (lf 9887797121270329483268) (lf 138547525812344) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655833) (lf 1144034160575987764) (lf 3825655833) (lf 3825655833)) (node (lf 122610245099727) (lf 1022424879364341808) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293453) (lf 7231916400593078714404) (lf 3293453) (lf 3293453))) (node (node (lf 12550660251) (lf 1135020366399242318) (lf 12550660251) (lf 12550660251)) (node (lf 4228259873) (lf 8043699252721969889338) (lf 4228259873) (lf 4228259873)) (node (lf 108807751456828358694338600) (lf 5903633720499123699724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 1153035865627951152) (lf 3260743) (lf 3260743))) (node (node (lf 125355601207458) (lf 102262098051116) (lf 125355601207458) (lf 125355601207458)) (node (lf 13758980235) (lf 963883578008715342) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913457) (lf 1153018271159943182) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539321) (lf 1153040264614051902) (lf 3539321) (lf 3539321))) (node (node (lf 26941189349391) (lf 9297996778346138517550) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1022425976460066828) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 84668569813018) (lf 1040507) (lf 1040507)) (lf 112159246352436)))) (node (node (node (node (lf 106663500660870) (lf 102262098051077) (lf 106663500660870) (lf 106663500660870)) (node (lf 8781505959783715618958) (lf 102258474139700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 1022405086409916438) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 7969786161343779700768) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 10603642932) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 1035930175722176566) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520221224992) (lf 1022431477239513148) (lf 193520221224992) (lf 193520221224992)) (node (lf 3162407) (lf 936839987327336486) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 138549069316216) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953832472922519257092) (lf 8412697184591615311930) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 792710506405560332) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 104459779162168) (lf 3440987) (lf 3440987))) (node (node (lf 3825541159) (lf 1035945568885194796) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 1144031961552912470) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 1153049057485979662) (lf 2056437) (lf 2056437)) (node (lf 10603560967) (lf 1153049061244076102) (lf 10603560967) (lf 10603560967)))) (node (node (node (lf 598033) (lf 113257214492679) (lf 598033) (lf 598033)) (node (lf 97318457376912) (lf 1035930175722176564) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076770979996205891734) (lf 124805307629600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9408965512754617893054) (lf 7231979448788838760480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14026940557) (lf 126454441230390) (lf 14026940557) (lf 14026940557)) (node (lf 8389107757) (lf 1135020364117164086) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076771388835266596) (lf 1022431477910601798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 855780690384846896) (lf 3473717) (lf 3473717))) (node (node (lf 8191075032088930599054) (lf 3624304684) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393151171) (lf 1135009369001230394) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389533805) (lf 122055186677772) (lf 8389533805) (lf 8389533805)) (node (lf 3424615) (lf 140751984590904) (lf 3424615) (lf 3424615))) (node (node (lf 3154485291) (lf 126451891093548) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300559) (lf 1035953266137808996) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131109) (lf 7010555464011580047382) (lf 8121131109) (lf 8121131109)) (node (lf 10604306544) (lf 127558247841884) (lf 10604306544) (lf 10604306544)))) (node (node (node (lf 11476770955) (lf 1135026961925505114) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136868) (lf 113257214492724) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12765696388194831515674) (lf 1022431475628900388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 999913477223612448) (lf 3547567) (lf 3547567))) (node (node (lf 2214797335) (lf 963882481047224396) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866543) (lf 126451354222646) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 15235530844) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440961) (lf 999903582692556848) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 125351036895276) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 1026932873280389196) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 720654011879129102) (lf 8523735143) (lf 8523735143)) (node (lf 3539313) (lf 122058407903292) (lf 3539313) (lf 3539313))) (node (node (lf 24741897609229) (lf 1026916379263418414) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 1144052852273938544) (lf 5436465229) (lf 5436465229)) (node (lf 7986798679) (lf 999913476552523798) (lf 7986798679) (lf 7986798679)) (lf 139647037456428))) (node (node (node (lf 112159850864778) (lf 102265185058860) (lf 112159850864778) (lf 112159850864778)) (node (lf 66524279119897) (lf 1135032458745249844) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245034143) (lf 124809469362224) (lf 122610245034143) (lf 122610245034143)) (node (lf 3244303) (lf 846766893926121508) (lf 3244303) (lf 3244303))) (node (node (lf 14698373275) (lf 1026940572411920474) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 918836586618650682) (lf 3825606689) (lf 3825606689)) (node (lf 128108541542568) (lf 6493974566855176880140) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440973) (lf 122057602596912) (lf 3440973) (lf 3440973))) (node (node (lf 1368103) (lf 927853678659469356) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 9298185947122674466894) (lf 14698504387) (lf 14698504387)) (node (lf 111225344864161882050265136) (lf 140747018272782) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3391869) (lf 891820484533469252) (lf 3391869) (lf 3391869))) (node (node (lf 34637770711055) (lf 918829989012013102) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 124809469067276) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 8560226083593100328986) (lf 2089211) (lf 2089211)) (lf 9060614196))))) (node (node (node (node (node (lf 90119) (lf 113258757996598) (lf 90119) (lf 90119)) (node (lf 105015240155307) (lf 963865985285799982) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347548) (lf 7010501426313609642016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9961593105863866925062) (lf 125354929586220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638710399003) (lf 8053981236) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699514015) (lf 114355853721656) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227927) (lf 140748494667812) (lf 3227927) (lf 3227927))) (node (node (lf 12684894363) (lf 1035953269224816740) (lf 12684894363) (lf 12684894363)) (node (lf 1441184869865881632) (lf 8412643141396086767674) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1007725) (lf 8560009903114404757516) (lf 1007725) (lf 1007725)) (node (lf 3440975) (lf 1153049059767681072) (lf 3440975) (lf 3440975))) (node (node (lf 88859811120685952419553286) (lf 112158239719468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1144027563506401358) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 7969930266636251168782) (lf 958563) (lf 958563)) (node (lf 3539325) (lf 140750642446404) (lf 3539325) (lf 3539325)))) (node (node (node (lf 122887) (lf 927853682484691020) (lf 122887) (lf 122887)) (node (lf 7583703087) (lf 125351036895284) (lf 7583703087) (lf 7583703087)) (node (lf 122610110882003) (lf 124804636835862) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544902529086) (lf 846764694902865952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731789) (lf 125354929586228) (lf 2214731789) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 927853678659469366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075)) (node (lf 3457325) (lf 7674701309857208188966) (lf 3457325) (lf 3457325))) (node (node (lf 122608365609119) (lf 837765192095219756) (lf 122608365609119) (lf 122608365609119)) (node (lf 15369543875) (lf 8486529196882861523002) (lf 15369543875) (lf 15369543875)) (node (lf 1958115) (lf 76971988418572) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 1044942872669356088) (lf 3375457) (lf 3375457))) (node (node (lf 3825606697) (lf 1026940568519524396) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 9298185953719744233562) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651)) (node (lf 10604306484) (lf 1044949469739319376) (lf 10604306484) (lf 10604306484)))) (node (node (node (lf 1384593) (lf 981902375571374166) (lf 1384593) (lf 1384593)) (node (lf 3557187619) (lf 927853678659469364) (lf 3557187619) (lf 3557187619)) (node (lf 8120901719) (lf 1022435873407041568) (lf 8120901719) (lf 8120901719)) (node (lf 2105598) (lf 8560145022098342395936) (lf 2105598) (lf 2105598))) (node (node (lf 3422740499) (lf 918836589168787514) (lf 3422740499) (lf 3422740499)) (node (lf 4228341815) (lf 1135024762163740726) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 972891875365814352) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 122057602302000) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 119852807651372) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 927853681478058060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389501005) (lf 5903633721598635327502) (lf 8389501005) (lf 8389501005)) (node (lf 3359083) (lf 140753058463800) (lf 3359083) (lf 3359083))) (node (node (lf 3959808043) (lf 139646433427500) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 1135032458745348196) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549861) (lf 1153018271696814102) (lf 16980549861) (lf 16980549861)) (lf 3490021381))) (node (node (node (lf 11476885643) (lf 126452897808486) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 117655261069364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331803290) (lf 1022424878693253158) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260681) (lf 1153040262600785952) (lf 3260681) (lf 3260681))) (node (node (lf 5973155865) (lf 112160790216780) (lf 5973155865) (lf 5973155865)) (node (lf 139650796044446) (lf 138546787516470) (lf 139650796044446) (lf 139650796044446)) (node (lf 66528037642341) (lf 17181728990) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 8560172052492199690288) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338083) (lf 139646432886828) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302214723) (lf 112158240014412) (lf 5302214723) (lf 5302214723)) (node (lf 7449731119) (lf 1153012773601722382) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 7969930293024530235454) (lf 3252619) (lf 3252619))) (node (node (lf 90671650296583557193433100) (lf 7600896323561772761134) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7583965201) (lf 1022405085738827788) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 140752387751958) (lf 16577781975) (lf 16577781975)) (lf 963865986829303854)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060614198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 1026916380069101614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728709) (lf 1022425976594284558) (lf 1728709) (lf 1728709)) (node (lf 114852565098911132447113276) (lf 7010510433512864399392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 113810124955787) (lf 138549069316140) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178115550791936065562) (lf 139646433427508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144036915530023070) (lf 15234465848) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 1153035864822644772) (lf 3162395) (lf 3162395))) (node (node (lf 1319053) (lf 1144039660281905252) (lf 1319053) (lf 1319053)) (node (lf 13356277955) (lf 9298086856935755857978) (lf 13356277955) (lf 13356277955)) (node (lf 1007727) (lf 7674584201973245181964) (lf 1007727) (lf 1007727)) (node (lf 3408215) (lf 122058407641144) (lf 3408215) (lf 3408215))) (node (node (lf 8486285992611741450374) (lf 1026933971449659436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 981902374027870294) (lf 51132727140365) (lf 51132727140365)) (node (lf 974931) (lf 972855591012335630) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 1153035867104346182) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1171591) (lf 112159246647372) (lf 1171591) (lf 1171591)) (node (lf 7583703081) (lf 138546787041332) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 1022424877887946778) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358887615) (lf 972865486348288032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5436088337) (lf 139648580960308) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 112158239719478) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 1044959920871243838) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 1153030367398641702) (lf 3457327) (lf 3457327))) (node (node (lf 122606218076303) (lf 981880382318559276) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 1035930176393625658) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859787) (lf 7674692288364302270476) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 114355383959608) (lf 3514795) (lf 3514795))) (node (node (lf 11879653543) (lf 1144034160575987756) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 9298194960918998990938) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056371) (lf 999887088273063958) (lf 2056371) (lf 2056371)) (node (lf 102265185689658) (lf 1153049061915164752) (lf 102265185689658) (lf 102265185689658)))) (node (node (node (lf 1812045835) (lf 117655261069319) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 112157702848564) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 140752723378208) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 882793494069411872) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1026922980225876026) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 1135026961187029046) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 124809469624400) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 7231970450385677025328) (lf 3440955) (lf 3440955))) (node (node (lf 10805821584) (lf 138546787024940) (lf 10805821584) (lf 10805821584)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 1153029269363392572) (lf 3285391) (lf 3285391))) (node (node (lf 11745452195) (lf 981880382318608430) (lf 11745452195) (lf 11745452195)) (node (lf 8191291231262545068174) (lf 126451891175526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523817079) (lf 140747555143702) (lf 8523817079) (lf 8523817079)) (lf 119852807585797))) (node (node (node (lf 9887652990688889487364) (lf 9060679792) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655861) (lf 1026940568519524404) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 96763667480624) (lf 8389369947) (lf 8389369947)) (node (lf 3195149) (lf 1044957170078908448) (lf 3195149) (lf 3195149))) (node (node (lf 1270046982567772170) (lf 981897979068366926) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228358177) (lf 1144052852273938486) (lf 4228358177) (lf 4228358177)) (node (lf 66528037642313) (lf 6493893502061884063756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 936845485690978352) (lf 3162439) (lf 3162439))) (node (node (lf 88255274378863047984037892) (lf 981886979388424236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1144026463994839116) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 792711605917188110) (lf 17114718415) (lf 17114718415)) (node (lf 3449251) (lf 1153035866567475262) (lf 3449251) (lf 3449251))) (node (node (lf 90673421238059478307602444) (lf 8486340039101441851438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912791199888) (lf 1022420478901846028) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543862660726840) (lf 7231916395095520575514) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 95666572296238)))) (node (node (node (node (lf 1335435) (lf 981886982408585274) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 1135002771931398190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2007237) (lf 124809469083662) (lf 2007237) (lf 2007237)) (node (lf 1153060609606975676) (lf 7010555469509138186272) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7600770206283894702214) (lf 918829992099020846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105016045559963) (lf 963872580610506806) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241787937) (lf 17181925432) (lf 6241787937) (lf 6241787937)) (node (lf 3195173) (lf 8560081975002093977638) (lf 3195173) (lf 3195173))) (node (node (lf 103364831690892) (lf 10604183664) (lf 103364831690892) (lf 103364831690892)) (node (lf 8338874188302428700867) (lf 963872582355566650) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 7231916387398939181068) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 891817184522125368) (lf 3277145) (lf 3277145))) (node (node (lf 1384489) (lf 1144027563506122796) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 9298194958719975735382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 679987) (lf 140747018567694) (lf 679987) (lf 679987)) (node (lf 10604306437) (lf 1044943972181180486) (lf 10604306437) (lf 10604306437)))) (node (node (node (lf 139271) (lf 981897977524863054) (lf 139271) (lf 139271)) (node (lf 11879694504) (lf 963872580610506804) (lf 11879694504) (lf 11879694504)) (node (lf 9076798002144061571270) (lf 1022408385615937568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106302) (lf 7010609512704666730528) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11879456911) (lf 117658348077110) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 1035941170838618166) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 124809469526084) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 140752387883046) (lf 3375413) (lf 3375413))) (node (node (lf 122608365592727) (lf 95665565057068) (lf 122608365592727) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 102262635364410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 1153029266142167052) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 118753430536248) (lf 3457381) (lf 3457381))) (node (node (lf 15637815465) (lf 1135032458745249836) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 1135026961187274842) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224480056518695862450) (lf 747680007689912342) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119857371734106) (lf 1044957173837004888) (lf 119857371734106) (lf 119857371734106)))) (node (node (node (lf 2885902347) (lf 1035947770123173978) (lf 2885902347) (lf 2885902347)) (node (lf 93091568025198314593337380) (lf 963883575726948404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388745191374874) (lf 1022420480512458788) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3449251) (lf 8560181050895361425440) (lf 3449251) (lf 3449251))) (node (node (lf 10604437638) (lf 1135009371282964538) (lf 10604437638) (lf 10604437638)) (node (lf 69823216705583) (lf 125352379449398) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 122060287008856) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 8560136023695180660784) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 113254932594732) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 981896877006602316) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 7231844330904412749838) (lf 8523751535) (lf 8523751535)) (node (lf 3457393) (lf 8560226102284798001212) (lf 3457393) (lf 3457393))) (node (node (lf 12550758539) (lf 918829986595913774) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1144040757646000230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 1153025968278323222) (lf 8523800679) (lf 8523800679)) (lf 126452897726508))) (node (node (node (lf 9731940491) (lf 95668115193900) (lf 9731940491) (lf 9731940491)) (node (lf 8120639543) (lf 1035953265466703924) (lf 8120639543) (lf 8120639543)) (node (lf 140202699612375) (lf 1022431476434206768) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221))) (node (node (lf 14698143899) (lf 1144027565653999694) (lf 14698143899) (lf 14698143899)) (node (lf 4094107697) (lf 8412634134196832010298) (lf 4094107697) (lf 4094107697)) (node (lf 128108608659625) (lf 6493929530858903093260) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342663) (lf 972874282710007856) (lf 3342663) (lf 3342663))) (node (node (lf 125355601207458) (lf 102262634922028) (lf 125355601207458) (lf 125355601207458)) (node (lf 13893198019) (lf 981897975981359182) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 936826793187803150) (lf 62129454063665) (lf 62129454063665)) (node (lf 3187075) (lf 122058542121022) (lf 3187075) (lf 3187075))) (node (node (lf 34637904994343) (lf 9371783754641110941742) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022431474018287628) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 140747823579162) (lf 1007707) (lf 1007707)) (lf 113258757996596)))) (node (node (node (node (lf 106501) (lf 102262098051079) (lf 106501) (lf 106501)) (node (lf 8781505959233624260750) (lf 112155286749236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 792721501521838112) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1140973581) (lf 102265185058868) (lf 1140973581) (lf 1140973581)) (node (lf 105015911211163) (lf 102262098051126) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520221159456) (lf 124807186972732) (lf 193520221159456) (lf 193520221159456)) (node (lf 3309863) (lf 91265639579686) (lf 3309863) (lf 3309863))) (node (node (lf 105014166282391) (lf 139648580960376) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953940559313576148996) (lf 8486484160886587736122) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 122058541875256) (lf 3473755) (lf 3473755))) (node (node (lf 7046766631) (lf 117655261069356) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1135024762164019286) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 6051252714582900473878) (lf 2007267) (lf 2007267)) (node (lf 10604306476) (lf 999917878491414608) (lf 10604306476) (lf 10604306476)))) (node (node (node (lf 598041) (lf 113258758275150) (lf 598041) (lf 598041)) (node (lf 11879645328) (lf 102262098051124) (lf 11879645328) (lf 11879645328)) (node (lf 9076798002144061472918) (lf 1022420480244023328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249059068) (lf 7674701306558673305632) (lf 17249059068) (lf 17249059068))) (node (node (lf 11879587985) (lf 10604118070) (lf 11879587985) (lf 11879587985)) (node (lf 68723570810925) (lf 1026938369496236086) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 882802288551723056) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843104918) (lf 102258474123308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007486173379) (lf 1144016568390189114) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 140746884349964) (lf 7584194637) (lf 7584194637)) (node (lf 3457383) (lf 14898921528) (lf 3457383) (lf 3457383))) (node (node (lf 3020251171) (lf 1144040757645852716) (lf 3020251171) (lf 3020251171)) (node (lf 122609573945543) (lf 1035953266674679908) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121131061) (lf 7231916392896497319958) (lf 8121131061) (lf 8121131061)) (node (lf 10604306552) (lf 17181687900) (lf 10604306552) (lf 10604306552)))) (node (node (node (lf 13624254603) (lf 1035953267681312868) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796951) (lf 113257751363636) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245066907) (lf 124805576359972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 8560226086891635212320) (lf 3383707) (lf 3383707))) (node (node (lf 3825410071) (lf 981896879556739148) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866527) (lf 126451891093558) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 127558583386204) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473729) (lf 8560145030894435418160) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 126450682740780) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 9371972922318135263308) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 8560009904213916385294) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 140750105575484) (lf 3359091) (lf 3359091))) (node (node (lf 33538393350181) (lf 95665028251694) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434573) (lf 1144052852273938552) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 8560226081394077073430) (lf 7986798647) (lf 7986798647)) (lf 95666571755566))) (node (node (node (lf 1171471) (lf 112160789856300) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1144039658134208564) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 1044959919931719728) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260687) (lf 855774093315080228) (lf 3260687) (lf 3260687))) (node (node (lf 102815008776331) (lf 119857371545690) (lf 102815008776331) (lf 102815008776331)) (node (lf 1441185969646010416) (lf 9298077849736501100602) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15638249640) (lf 720652909951582220) (lf 15638249640) (lf 15638249640)) (node (lf 3457357) (lf 1044931877553274928) (lf 3457357) (lf 3457357))) (node (node (lf 56628540137507) (lf 963882476215304236) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504331) (lf 1035941171509903438) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 1153024868229808142) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479))) (node (node (lf 91277957943850287122169894) (lf 7896134300734210031662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 1044959917515800588) (lf 1761491) (lf 1761491)) (node (lf 2056411) (lf 1153035864151556122) (lf 2056411) (lf 2056411)) (lf 9060679732))))) (node (node (node (node (node (lf 548871) (lf 117656804573238) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 8412697177994545545262) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 1022413881966198798) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347516) (lf 7674584212968361459744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 96217938927759) (lf 126454441230380) (lf 96217938927759) (lf 96217938927759)) (node (lf 94905178124558541550665770) (lf 138546787516468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088654) (lf 124808529051704) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277079) (lf 7674692301558441803812) (lf 3277079) (lf 3277079))) (node (node (lf 1269901) (lf 125354929684580) (lf 1269901) (lf 1269901)) (node (lf 1597507) (lf 8486430117691059191866) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 1153009474932572172) (lf 893003) (lf 893003)) (node (lf 3457359) (lf 855787287454646328) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 1135019264605519916) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688525) (lf 1144027563506466894) (lf 51132458688525) (lf 51132458688525)) (node (lf 958547) (lf 936826793993306126) (lf 958547) (lf 958547)) (node (lf 3359103) (lf 140752388128836) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 981896878013235276) (lf 188423) (lf 188423)) (node (lf 3288703017) (lf 126450682740788) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748119) (lf 124809469149206) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953183) (lf 855771894291824672) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3288473613) (lf 10604118068) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 963882476215304246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 1022431477373730878) (lf 811043) (lf 811043)) (node (lf 3359023) (lf 855775194840023078) (lf 3359023) (lf 3359023))) (node (node (lf 105014032031895) (lf 918829986595848236) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369609413) (lf 1026922977138868282) (lf 15369609413) (lf 15369609413)) (node (lf 2056431) (lf 122055186382860) (lf 2056431) (lf 2056431)) (node (lf 3408225) (lf 122059078811704) (lf 3408225) (lf 3408225))) (node (node (lf 7046832169) (lf 119854284357676) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 9371972930014716657754) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 7231844335302459260950) (lf 2023635) (lf 2023635)) (node (lf 10603642885) (lf 140751447752784) (lf 10603642885) (lf 10603642885)))) (node (node (node (lf 11275468934) (lf 1026938371845161046) (lf 11275468934) (lf 11275468934)) (node (lf 3959873587) (lf 963882476215304244) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 124805307924512) (lf 8120901705) (lf 8120901705)) (node (lf 2105596) (lf 1153025968949411872) (lf 2105596) (lf 2105596))) (node (node (lf 5570224147) (lf 927843788423544890) (lf 5570224147) (lf 5570224147)) (node (lf 4228341807) (lf 1026940568519524406) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 1022435876628267088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 1044931877552980016) (lf 3309881) (lf 3309881))) (node (node (lf 270361) (lf 125351036878892) (lf 270361) (lf 270361)) (node (lf 1035945575395639430) (lf 8412679180088710447180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 6124994650483552600078) (lf 8389500973) (lf 8389500973)) (node (lf 3391851) (lf 7674701321951836094524) (lf 3391851) (lf 3391851))) (node (node (lf 3154468875) (lf 1144052852273938476) (lf 3154468875) (lf 3154468875)) (node (lf 122609439694991) (lf 1144039658134306916) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072821) (lf 936831191234314262) (lf 2072821) (lf 2072821)) (lf 9060122668))) (node (node (node (lf 13624369291) (lf 126452897874022) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 117655797940276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 1022431475763118118) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293449) (lf 122056528855072) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1135019266887614540) (lf 1269787) (lf 1269787)) (node (lf 139650795946142) (lf 139646433361974) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454227529) (lf 17181925598) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 1153029268558086192) (lf 3227973) (lf 3227973))) (node (node (lf 55528894308389) (lf 918836583665713196) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107553867) (lf 1135019264605814860) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 792711603501269006) (lf 17114718439) (lf 17114718439)) (node (lf 3375481) (lf 936853182272372798) (lf 3375481) (lf 3375481))) (node (node (lf 90673421238059478307651620) (lf 7896044228741662457902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466164312) (lf 1153049058022850582) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981880385338818606)))) (node (node (node (node (lf 1138823) (lf 9060679734) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 1026916380605972526) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449541) (lf 1022431474152505358) (lf 16443449541) (lf 16443449541)) (node (lf 141304224653501) (lf 8560036935707285307424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 113811198697611) (lf 139648580960300) (lf 113811198697611) (lf 113811198697611)) (node (lf 94905178124557991190806554) (lf 1144052852273938484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144036915261587614) (lf 127558583386168) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195163) (lf 140748494962724) (lf 3195163) (lf 3195163))) (node (node (lf 1548449) (lf 126454441312358) (lf 1548449) (lf 1548449)) (node (lf 13624713411) (lf 8043744288718243676218) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 792710503989641228) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 1044938474622779448) (lf 3424599) (lf 3424599))) (node (node (lf 1035920284480454790) (lf 113257214492716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 1026938370301657174) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 999917874062229518) (lf 974899) (lf 974899)) (node (lf 3473791) (lf 999917877820325958) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 112159246712908) (lf 1237127) (lf 1237127)) (node (lf 7583703057) (lf 139646432886836) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415303) (lf 1022431474957811738) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358756543) (lf 87967104696352) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5436219409) (lf 102265185058870) (lf 5436219409) (lf 5436219409)) (node (lf 8389107771) (lf 1135019264605519926) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 1022425980218163268) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 999913477626265638) (lf 3522863) (lf 3522863))) (node (node (lf 122608365592731) (lf 1026916379263352876) (lf 122608365592731) (lf 122608365592731)) (node (lf 47834057990211) (lf 1035930176930496570) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859755) (lf 1153024868095590412) (lf 1859755) (lf 1859755)) (node (lf 3375461) (lf 122059749982264) (lf 3375461) (lf 3375461))) (node (node (lf 15637749927) (lf 1035953265466703916) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 119854821408858) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 8560009908611962896406) (lf 1859795) (lf 1859795)) (node (lf 112160790339660) (lf 122060286951512) (lf 112160790339660) (lf 112160790339660)))) (node (node (node (lf 2885787659) (lf 117656804786262) (lf 2885787659) (lf 2885787659)) (node (lf 12483715234) (lf 112158239719476) (lf 12483715234) (lf 12483715234)) (node (lf 51133398278171) (lf 140754333990944) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 8560172043696106668064) (lf 3293443) (lf 3293443))) (node (node (lf 10256632912558071889926) (lf 1035930179480633402) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8523341871) (lf 1144034160575987766) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 7674692308155511570480) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 139646432870444) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 9371909871923351961676) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301)) (node (lf 3375473) (lf 1153030368875036732) (lf 3375473) (lf 3375473))) (node (node (lf 12550791339) (lf 95665028235310) (lf 12550791339) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 1135033558256975974) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147495) (lf 1153024868766679062) (lf 8121147495) (lf 8121147495)) (lf 119852807585799))) (node (node (node (lf 9887797105876965343236) (lf 138547525812336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136309) (lf 119854284357684) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 124806381371440) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 140752387833888) (lf 3244301) (lf 3244301))) (node (node (lf 1270064574753816586) (lf 113260301779022) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228325425) (lf 7600977394952135344186) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 999913478297354288) (lf 3211591) (lf 3211591))) (node (node (lf 88255274414891845003001860) (lf 1026922976333217836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 9372081008709192351820) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 999895883829346318) (lf 17114718383) (lf 17114718383)) (node (lf 3473785) (lf 972881979291402302) (lf 3473785) (lf 3473785))) (node (node (lf 1433647) (lf 837765195719196718) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 1022421578413490188) (lf 14027440272) (lf 14027440272)) (node (lf 13872496542763149099064) (lf 1153018271965249562) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1135002772669693998)))) (node (node (node (node (lf 1597579) (lf 1035930175722176517) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 1144009971320356910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134154915823812) (lf 1044959917650018318) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153060609606910140) (lf 7231916398394055458848) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7600842263877932630150) (lf 927837191353778222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 981886979388424246) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973352481) (lf 1022424880169648188) (lf 5973352481) (lf 5973352481)) (node (lf 3227941) (lf 1153018272770555942) (lf 3227941) (lf 3227941))) (node (node (lf 88521357615247) (lf 138549069316208) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 963872582892437562) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 936853181466918968) (lf 3359067) (lf 3359067))) (node (node (lf 2751782949) (lf 981902372551442476) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 117655798153302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111830139851395718072385586) (lf 1044957168870948878) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 126452897726469) (lf 140750776664134) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 204817) (lf 1035941173053407310) (lf 204817) (lf 204817)) (node (lf 97318457376912) (lf 981886979388424244) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191327264458147414166) (lf 1022413883174158368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099733975230) (lf 7674692299359418548256) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14026940559) (lf 119857371365430) (lf 14026940559) (lf 14026940559)) (node (lf 4094074925) (lf 113257214492726) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 1044959921273897028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 1153049059096592422) (lf 3391797) (lf 3391797))) (node (node (lf 122608365592719) (lf 1135002771930857516) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217785703672605851654) (lf 1135009369001164858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1153030365653811212) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 122060286918712) (lf 3359079) (lf 3359079))) (node (node (lf 1044931881915957412) (lf 1144039658134208556) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12322920480632667160590) (lf 1144034160576233562) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 1153012774138593302) (lf 2007157) (lf 2007157)) (node (lf 125354929872996) (lf 140752388292696) (lf 125354929872996) (lf 125354929872996)))) (node (node (node (lf 9597722763) (lf 119855828041818) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966136882) (lf 981897974504865844) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12765696388745191309338) (lf 1022424878559035428) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3482023) (lf 1153030366995988512) (lf 3482023) (lf 3482023))) (node (node (lf 14362534022) (lf 1144016570537721914) (lf 14362534022) (lf 14362534022)) (node (lf 69823216672815) (lf 1135032458745249846) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 124809469689944) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375425) (lf 1153024870511509552) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 117653515976748) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 8486529206778466173004) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 7674566188674247294990) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 1153035866433257532) (lf 3482023) (lf 3482023))) (node (node (lf 837765199679471754) (lf 927837185984872494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 138546787582064) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 999907978994302998) (lf 8523800663) (lf 8523800663)) (lf 9060614188))) (node (node (node (lf 13758472331) (lf 10603626540) (lf 13758472331) (lf 13758472331)) (node (lf 3825639449) (lf 125351842578484) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 1022435874480783408) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 8560081973902582349860) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 117658348290134) (lf 12550627467) (lf 12550627467)) (node (lf 4094107681) (lf 8486421110491804434490) (lf 4094107681) (lf 4094107681)) (node (lf 15638249700) (lf 6493947545257412608012) (lf 15638249700) (lf 15638249700)) (node (lf 3375437) (lf 999917876343930928) (lf 3375437) (lf 3375437))) (node (node (lf 15302172834) (lf 1135009369000722476) (lf 15302172834) (lf 15302172834)) (node (lf 14698537163) (lf 981897976518230094) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992464) (lf 78071500046350) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3219847) (lf 140752388079678) (lf 3219847) (lf 3219847))) (node (node (lf 26941189316623) (lf 7600977388355065577518) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 1022435872064864268) (lf 5839151171) (lf 5839151171)) (node (lf 1007675) (lf 1153024869035114522) (lf 1007675) (lf 1007675)) (lf 119855827861556)))) (node (node (node (node (lf 303109) (lf 102263641997370) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 113254932594740) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1022425977131155478) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093884496544902529086) (lf 999895885037305888) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731791) (lf 112160789856308) (lf 2214731791) (lf 2214731791)) (node (lf 9224227824150620029098) (lf 102262634922038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193519952724000) (lf 124809469460540) (lf 193519952724000) (lf 193519952724000)) (node (lf 3375405) (lf 1044926379994841126) (lf 3375405) (lf 3375405))) (node (node (lf 122606352326807) (lf 1144052854421438588) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940561512800755716) (lf 981886980865081402) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 1044939574134423608) (lf 3490139) (lf 3490139))) (node (node (lf 3288670245) (lf 117655797940268) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1144031961552978006) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 6125039690877872898070) (lf 2007251) (lf 2007251)) (node (lf 95668115922990) (lf 8560262142076933308496) (lf 95668115922990) (lf 95668115922990)))) (node (node (node (lf 79791760605869320014184452) (lf 113258758340686) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 102262634922036) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1022424878290599968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249059068) (lf 7969849211738563002400) (lf 17249059068) (lf 17249059068))) (node (node (lf 14027071633) (lf 10604183606) (lf 14027071633) (lf 14027071633)) (node (lf 16980091067) (lf 1035945568885194806) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 124807858061382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 936845484885475376) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140627843104910) (lf 112155286732844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023044291) (lf 7896134317226884448332) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 1044957168736731148) (lf 7584194605) (lf 7584194605)) (node (lf 3539303) (lf 17180622904) (lf 3539303) (lf 3539303))) (node (node (lf 3959791659) (lf 8053981228) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 9298194966416557129828) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566565) (lf 7674638250666331865110) (lf 8389566565) (lf 8389566565)) (node (lf 138549069406332) (lf 140753058463836) (lf 138549069406332) (lf 138549069406332)))) (node (node (node (lf 10403045515) (lf 125353386180708) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 1135020364117164084) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245001371) (lf 1044959919126413348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 1153035864554209312) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 1026932875830526028) (lf 5972893719) (lf 5972893719)) (node (lf 140200551768223) (lf 1135033558256894006) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642343) (lf 17180680284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 1153025970023153712) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 7516635180) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035940071998275660) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1153009475066789902) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 140752388063292) (lf 3391859) (lf 3391859))) (node (node (lf 26941055082509) (lf 95665565122606) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 1022395190134030348) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 1153035863883120662) (lf 7986667575) (lf 7986667575)) (lf 837765197262700590))) (node (node (node (lf 9961448974183116652550) (lf 113260301500460) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8120639513) (lf 126451354222644) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579599) (lf 1044931878828441648) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326223) (lf 936838887815708708) (lf 3326223) (lf 3326223))) (node (node (lf 120409073901723) (lf 119857371611226) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441185969646010400) (lf 9371864826031473524794) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 15638233256) (lf 7231844329804901122060) (lf 15638233256) (lf 15638233256)) (node (lf 3490125) (lf 140749300269104) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 981896874993221676) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 9371981930616901648462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488242360368) (lf 882783598464761870) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3441021) (lf 936856480807256132) (lf 3441021) (lf 3441021))) (node (node (lf 91277957880799342247591950) (lf 8486430111093989425198) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1794259) (lf 1022399588314824718) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 140747823874074) (lf 2056379) (lf 2056379)) (lf 138547525812276))))))
set_option maxRecDepth 524288 in
private def p28051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e4250855102f618943c6878f0caa195c39d86ad209227440c39059150141268248a84a0d70bd413350698eda1cea824c55102f6412282ac1c503f941460dd822303f941060bd904102aa41544e881890ade4144546506789b2136c8258a78a0a32a1454085d50946154430e878d0caa1cec26584db14f217248284fdf9fbe1462832c333099941560f79055151a1ff42b38190a0c71cf43ab8710a0c317645155055a0aa2a1282bc1bb059e415a82fc7570e91415e312878f0cae1ab411081fca0ab415453885f50aa205ec51582d70bb218943c786570d5a412682481bb12954156820815d02f64154540856b0ad2159c4e88a85151a28ac82b855114ba2a342ec85f30c4a1e3c32b86ad0e0e1e1c32e874f07be416c824505d848e0a1a82dc5090a2e15f40f983b4a0ab41542ee8a2aa0a3149428d9050a0ab131482a8a7909fa416a82ad05515162a1429d84a30aa205ec26d85bf09961cdc32e872f0e9e1de425c853b0be21544303857903ba252a82dd04102aa149428d85c9097d4156251904102ba05542a8817b20aa416626584d9209629e426d8a84a097149428d904aa0af14ac2939056a0ab1cec32a878d20a9415e16182d5115228fc07f82a6a0ab154429485270a4a146c1ff85c70b6a1184308862720a72a3430ec5f30c39414627e84bea09f0f5c2bb50418ffa4102826c5c70c21412e2e284be8def114c1cb87170f121bda3a0c6ed0e81412611281fca08f1c5c822c7890ef1410e3ab86aca083062c2b5818e8ccb1d34332503f861a0d1281cc1ab207140f601881ad0412062a81dc40308c51096212842b0b6940ce8198e1103523882819c1a5034e38c2267c4cf206540e60aa8172a06f40dc72783531cb93926724834d0696392a724ce5306a6392281bc35b06ae392a819c031206540d6170856f05c940ce0c78019068d40c61de83eea05f00cc023502d9ce215d472f4e6d9cda18bc738502b895617ec2f085b48d2b1ddc34a5029835600c40aa818e8ddb1dd437650278bf2152c2e28612a04b140c306901d8ef21974364875d050e14542cb45038a0614242cb82870ec21db436646ff8dfe146432c874aa03715c41ea4ffb8f121b227f4c7890e493f66329878a9f970f6c1b08396880f101c2344bd18942170c2a18ffa96fb17e430c49b9827a083409d450d93723f2c5e7850d0cba1c944878fd917a22ea407a85f91fd211dc23d8b9316fa0ffc233837116be0f6c24c84451799406625484bc97a32f444dc500785420a8c2d085230c312f465e88fcb179e3f6480390190c8a3d7280cc2b714fd402634287650cf5401e2f982a9057e2cb453f81bf0592090c14386cb0da2194c32c878b0e3e1884311858d20353f667e58bcf0bf2243c5e885f31fb22ea42358b5f0a9e171c30c82a9057e2cb453f81bf0592090c14386cb0ca61e2c8044fd98bf217cc07a8fe920321e2c32986cb1f8e17e429085c70c320aa415f8b2d14fe06fc7ec8ffc9fd30ffc2314fcb8a1a19743bc890f17a217cc7e587190ca61e2c7e7846d08e22ea45af85fd01ea40641b884649f97151c5e8850d0cba1de448785f30576181c305858708da11c48128ba916be339e1ff8bbb8bfa0dc4233450d8d921c5c3c38bbb17a2243c5e7901d0be614345be85610c461874161858d204a190c16482cf19ce2cb45088fcb1fd11436803850ca04b039c07a8ba908da1152286d01d0a1a2ea47f5c5fd01ea0ddc232450d8be618742878621058611b42298feb0a1a2cb280ec5f320322ea4236902316fa12045c985d707ea4072811c5f30ac20d9c30e858d08a540662f9847708f62e4c5be85d720452eee3648bd10be62eec15482bf165a29fc0df82c91ff92eee5e885f90f0e1d144879019175203d45dd90250c312eee8108b5f0a9217e42f985210a46152c2328fc9177611ec59684a116fa06fc2b083610a3140962fc85f30b3e119c5e683770b9a2df4811c5610c3940862fc854f06e218642cf8466a03317e44878bd120322d7c80fc54f1f99407630e901b8a1e114a80cc7870e2e17cc235836308a6115c2c683f51726188430e82c30ac23fac5be8b2d09020a147ad50178f260c0436fc65b0dbd40567e88724a027182c2848286a02317f4201847306ee1182807c5fd080611cc1bb8468a01b12a419384c2a01717042a382bd0c0d402631090078bb22b6a802c5f320093ffe2f98fff0cba1de47f786cb0ca61e2c802c6210c46160c28086069fdf0a242c48feea0071e2c800c77d0d953ffe2f986c90f0e0a242c786209ffb090c1434ffb82d212ea7fcc3db09313fce2fc8ff29fef17e47fac5c71fe7191430a4ff18882051424f4fef851614243034fed8be61c5c38c865d0ca61de43c586050a0218727f5c5ff0be618747e5850f0ac6115c50880e71fd3073c1534fe78bf2171c2a786450c213f962f986210f16194c38c83630a923f8c2c884529fc717cc2b181bb0c3e3f8628c878b1fbf1df43a34fdd848e0a327edc24d031d14362ca85110a1a3f6c15782869fb70b4c56d4fd9858a2b6a7ebc4450ba23f562de82790bd53f4e36b8fd18f121e1a7e7c5470576182a7e6c5c70c313f2e56d85d9049a2194310861d05860b5c2a88561121e28445be81cf0122087410c81ad031d3f2623385b305493f1e1ff84669f8b119c203c40700353f0e1b083330765) (q (ReplayFast.packedGroup 6 0xa4c83a46238c46039c86e8a8b097a27440e785f30bfe1ff407d80f714e241cc0ff846d08ad188e86e8a8b097a27440e7861b0be6061c2ff87fd05460a9416182d90b620934515872b21be29c48208a4f06de14d42b8848c83ff0d7c1b381ff0a6912f62f98563059e43a425e82a90ac617cc35087470ef60afc545894b0376151c110909503d2181c03585850b7e146453c835f070e293c8338327074d12f625e843d0ac617cc2ff862315163aa4329874721cd3aa616785630be64382311cea9097a039c16785630be60a4c3114ea9859e158c2f98ea90a6e4394545846f149e15344a58a790b7e188c3c3865d0ef24112872cea9059e158c2f990e50e8e43a632990e18f16188a754c5ff1d523f345454ea98c3212f625e90e9151512f625e90e11d5143161b683a0a11f1c643a3908e897b438453882cf0ac617cc31187870cba1d3c3bc90e915164104527894b0be643142a390870c0a29742db85bf06da12f453c50e9859e158c2f986230f16194c3a390e114e217fc873cfcd21cb14dc2a7854b149e252c53c83630376128428c50e38c16151452783711f8d43863fe90df8bfe3f141528fc9049a420286ec61b1feb0afc2ff8ff4a03f0afc80f44bd8a9a0c9c25e83a109b20f5c2bb8a84a03f17fc80f468d8eea1a32332c665007d3f162ff853303a607547e250ad8bfe11b42358a8b215a293a86dc1b309f91c0e3a3877d0e051b1e39186c6a1b30fd421050d78bfe0b6c31c50d58cba1a7a869c5a9053d43462aa861ca19f1d2428c50cd8bc618ca83fc5ff0b66093483f8468a19717fc23185b3054d4326329877aa18f0f742be50418bea0d8c2a29040a18b17fc25484ab0a5e16c453c8a81054a150c2ea855b05520afc30e8a8b0f0e16fc32e87790c0d42562a382bb212a42e2861c1cf0a69430604883d0a17f0c9c1d050bd8bfe073c16d856f053e16a431d50bb8f121c5a83ac5f508ae11542879074a1731ab431150b78be6188a85ac2bf0bfe42ce2e38614830f061c45450b18e5628aa856c2bf203d40f62b08622a00f11ac5274fe58bfe401a7f1c77b0efa1b62754c46d14e11cae2ec8620852717c43c3878b0cba194c3bc87190525196632c872a8c3311b421e429388ae115428385870c0908e6236847114e20dc45274187830e14cc1498619047219040798ea884730afc29985210bfe08e414f4eb58aaa338e2ec861c8c330a4c0c385290bfe18e48584293830e0d7c16182dd05b22a3451589d10bb20a4c545864119c6252c2a38fe2852714cc2ff82bf052603cc15242938a4217fc11cc5a10c31061e14980f3030e42b47548a8d047229c42ff90b305860b6451589d10bb23d0c67285351fca0a947af824d05ea0bdc7818e6f207a047475a82631bc93f962fa86210f0e19743bc85370552419c527846b1fca252a859cea9216342c454641879d522a348568187216328ac1668f76830f061c16c8a2b13a23d0c75a82631bca04c46cc81f7215f08d478150ad8c8a3aa62ff82dd054e16a48538a2b030e15bc2b389d11d522a02149c23914e242b454685230bfe0a4c7e68a8b08da19047de4293839e27444a5829304420b3c11a8edaa15b073c4e881d30a561ff416e90a70bc228ac54081931d5305fc1658ea8a157151c84a861ca153100400d50a78bfe0b7431d42398bfe03fc23242358472011411a50a58af6182a851c07d07a142862ff80ff20e110f607d8a70886f10f42d38436a13f158c2f985d905ae187a84ec37906ea006a84dc5f30c0a195484cc5f30baa156c30f5097895615a41a085e509ad425632a860aa1270b6c31a5091895612bc0c64fe19fc21872847c4530b221462846c65d0e8a1462845c51903fa1d1c3be86a88e3f196438f50898a8a11bc843c5f320f61814842c7790cba1c5c3c39022a0f70d9c2b085f30b06161c30e907b08a5420e3be8718a1030df483fc37b003541f6322902686df0dcc1b7801aa0f73f6438c50798f0e41ba83bc22b0af141d62c6861ca0e712b4257801aa0cf153c2a68a8b20ce29e2838c40308ee11a2837d0610c3941b62eb861c8dfb1d5c37e50678b7e181a82cc57920af1dec3be8750a0973f443a750498f121d3a822c2bb0c0d41063c586530e321e1c32e877908de18142c3845298ff1554365c5f30c3d1abe115857c8cb712a42e2854b097d195e0ae8192899b02440e782d90431080e0e78218830f080c54686ad030e2a2c2668547129519568228786899b146c2929041035e06ac0c38a8b099a080c54690610be2154430f87870cba1de4303857b8576252a266c5b70b7e12fc53c4203830e2a2c82081ad0aa205ec2b6856f0ace297454289d1150214ec51582cb040628fc26682dd11511336542856f13a2089476f862b1db5080e2ee85f1038a091c101828707630ad44a5420389461b2c36786530cae1aa439c8749040613341d88518875b196c3574187830e252a0ffc57114b9061e0c381ff20c22a320ffc1870ade159c54289d11502088c2ed8a67208206ac54285671502419c0d781ad1152120c7804187a08206ac0d7904b14f2150c25081ad0aa205ec0c38a8d0ada15bc2b38a5d150a274454081bb0446419c63f84cb0e6e1ce439d865d0ca619543a787470d5615ec28c83ad03fd1ab61668a2a830f28ac16681868c4b17cc82b41878be641040d581af2096) (ReplayFast.packedGroup 6 0x3f1a351c7330eda1a8a832c22120c9424e120826d04cd423e82186ce8d4f1e243535087832e31aa83cc207041a0a9a640c03f190201ca833cffb0dad41960dd81fc8e2f1c5c3c4872509311cee39d876d0e09418e3ab87348ab7156c26446638eca198c01f47098e1200fa0c6c20903194186214843102811a063ba86808ebf1df43af8596a0bf11b4843505d883a20ca64ac1f7083a1f92640c66d0cc1313e64a8c8105f6313a829c2690f1a1b063b686c0a09b170c3b0c76d0ec2165a35bc77d0d6d19de3ba8676a093176c20f9063099119b63bb866ca08b02f402350238cda1ddc34147098cc61d9438446978eca1a5a7f4c0b7008d3f4e7e982fc9f9b17e47e64fe1817e0fba7ecc24d06dd3aa62fd856f21251e1e2fd85e10ace18d23a4c5f705a61caa30fc49d1fd21c5a2bdc5fd209907260df81c902d50a4e2fc904c830f187c1498a3f030e42d45454187a0ca29c4236857b0552419453885f5052628fc0ff8a8d030e14dc30587790f121c5c82288a88e8b02f40a6457b8af60a4c51f81ff151a146c28f85230c3e1c3c16d89d1150a089411a8ed68e1f434c31a47038eda1c3a149c53705262a2c2a78a85149e252c3c38a710e06143c1b08a5d1d5211e454683e120f21e243a786ae8e070a4c5458a850a9629e42a78a4f1fb229741ee85570a6e12844a581bf0bee14643a287890e9e15dc26d8a8109b21d243ab878f0a3a146c381832b09a2172c2f090529fb31e1c53882931516252c0df854b14f2128454285f70a6e3aa423c90229d531e1c84a4e8d87fe11823c3c2931516252c0df854f149e2a142fb853706c61e1c7468a671d52297423f8a8d0aaa11ac8378fd9211d3aa67468a6705262a2c2a78a4f06c6252c0df854b14f2128454285f70a6e147428d855707ba1c0c28c832b0e8a1e243a7857709b2136c54085e509a13a361498a8b0a9e293c1b1894b037e152c53c84a1150a17dc29b8fe1151a3a347548a5d0aae0f7428c857720921d12754c5370bee0a4c5458a850a9629e4250894b037e153c52783631fc22a3475487869d1b1e1c1498a8b0a9e293c1b1894b037e152c53c84a1150a17dc30f85370a3a146c26c84db1502178426984d120720cac3818a5d077a0cf419483e11f0212d474647038aae0f7428c870307651e1e1498a8b0a9e293c1b1894b037e152c53c84a1150a17dc30f85370a3e146c3c38a67219a408e54685550a321d243ab878f20dd1e1e1498a8b0a9e293c1b1894b037e152c53c84a1150a17dc30f85370a3e146c7f08a8d0c661e1c2f086cf15021d5c2a990ce9fc315542eb8fe08f0f252c0df85f70c3e147c28d8639058628ac12382ad050d1cf606080468da71b8436942938526252a356c6c307631d5c39e429385261e243bc82b50bee14dc1d8906708e2293a32ec51920be1b3a149c8a9056a1b2432e8a710d5a2a343c3902308ee0a4c8368a66a04719748118a709fbb17dc169905c8d5b06fc454847d1fba28aa32ec8a90e2e1b240df82b50bee187c28f851b0d5a2a34822863905861972822c483090a299c52e846d06ce1c02356d0a5037e0ad436485f70cbb0a1c1238a2a8c3f2a1432e8a8d03fe28fc2f985370c3e1e1c3c487792162187c3c387890ef21ab453c84a10f1e1d5c3a4865d151a15548328a7103fe28fc2f9853706c6411428c46ada0ca29c432e8a8d03fe28fc2a6854b149e2a2c23783b08c3f197454686ad0aaa17cc830861ea163293c2a7906712960ad454550a585a628aa84dc5f30c3e163c14342938ac20a4c52e506587fe147c290846701ea22a232ec65d14e24194454509594e20ffc290851f08c141d67fd8778a0cb11f48115045837e252a7eec2470bee148428f851b1fba0a1c07382c308d2169c31d50238a42147c07a84649f8f17dc162905c876317dc29b83b10c151c061fa84528cbb1c04323865d147e153c3078a85149e252c15683e104563d44768877b81820fc2380c46d08d62a2c2a78a4e8cbb148c3bd865d151629c423685230cba29c47e38a5d06ce1dec54585f1030e18bc29b90230e02115a811c5230ef62a2c2f8865d14e214dc28f80e705460aa430587790f121c5c22983f514ce120c4544fc7830e3aa624288a88e031c5c3c487008ef707fc54681870bfe0afc85a862f054603cc45447018ef2429232ec1ff151a061c23e88a888bf17fc16d856f0a6a117c1be837b0ef60a9a329c7790c471e24380443d894641920ffc1ff0e32194c3c585f30d5a42c20ffd0dd151617cc0c3843d149e07fc837850f0ac22974238862314e2114c1fa8a67090222a2311c1ff20de158452e8187052711ec45441ff887a293c14981ff0a42437454585ff20823f1c53844bd8baa156c30e443d83fe14dc86e8a8b0be6252c54282bb0aaa419c32a90b8847302d404a41ffa1ba2a2c25e89d1039e17fc149823903fe12a425585b114f22a0415385bf0a820b0c84d41ff8be6188c1548293047210f453885ff097a27440e781ff08a616342c390dd15161ff430487790cba1e1c811906f0c4229742a882c30a6a0a9c1ba83790ef7093400d443da1ba2a2c25e89d1039e17cc2ff843d20de1e1c32e877921c51d1e29685af08cd10f62a885610a6a0ddc52e4239887a29c486e8a8b0bfe0ffc11c84668c330ccc264443da1ba11b4545429381ce43745458619087a))) (q (q (ReplayFast.packedGroup 6 0x3aaa8cac5b92219464e1238288a3230db4244470f8a36148c387518f8b32168431a852b053d46362b781cf0e1d462e11082fca3130c8420b51878bc618ea8c2c0fb21bd460e07d8bbaa3030ab40df828aa2ff15c429a517d8dea1b328bdc3db072545e630086468e130d6c0d483e78e120f9a8bbc27904ad45d62e685b91fd945ce3c590c90c0945c62a085bf0c0945be1b88e8ca2db3a34290857aa2d717842b38632a2d3151c15d86069fdb3fb422985070a1e181432a861ca2cf400c31051658c0a140430e51639fa2114c287861ca2c3136419584d0a2bf11042f3515d87fe105a8adc6550c0d45662b584d0a2af05640b85155861a0d0a893c44b224d454e238910d07b641e683c87829ffb11c47fe5151a0ea0a228a7c5670bc2135c26881af09fd453618b914b87fa105a8a4ce5f1cae0ebc6af5147835e062a8a2c6e7063d450e8418452a2830c6c36a803ea27f16ec25b513d8c32179c89dc70b0ecd44e60e7821ca23b152c88e5137a1921da289ac5bb09ba17a2899c6f50e3544c610c821b039a063a897c41f0e061c6a896c1cf053d44ae1218288a2531a6c18d512787fe44961938416a2470afc17051218d02194288fc5c9203144762e29018a17f153485f511b80be08e204ac05f012944661b88460a22f11ac1b18700a22b11c47de511388da3ef2888c56f219941262359048a21f15bc31c510d88e2442e2a286049f9315347e451098a9e0a4a883d0470c111d561ed8754a20b16e42a2846f20a2411c30251038e0e1c72867c56d219942ae214844aa0f3196424c505b8a9e1842828c3f508de41261b18452a04b153c1d250138b8a152c3084ffd87b63e9a7f7c1b102f13f3e1b384529f93172419390189f8706c40b84eb3836a13f2640c56d0c651e263828703083d026605a80988efb06ec39943cd8a520f323bbceb3098e3e423bac30d068d1db600e8c8088bf073c22f476b8aca416a37bc5f50ded1d962f890aa8ec717c481245fd8be2404a030c02d00c114162519048880f17f420345038a0a140a3aec5f11fdd18662ed86188e1f17ec38746258ac618923abc5ff1f911d562ae8fc28e9b17fc83c474b8bee3ff22adc4a30ab50636018818c8393007c0e447018bea1c023a1c5f11f9d1cde2ac90508e5717cc3954731817208f2145c5f7051512de25084b68993128c264416d803e05b20b7c01f02dd05ae00f816a8637008418d431d80420c72038c01d00e101b600e806c80df00740374073803a01ca068c02701a1034e01380d2819f009c067407f804a01fa041c025010502060128080810b009404241838052060a0c0c02903010c7e010831e830b00a40c2433780560cda19cc02b06710cd601583348c4317cc31044cb8946132a350c77d0d411be63be86f88e5b1df439846678f12199a385c7890e6d1bce3c4870a8c9b1d3432646718e9a19c2358c74d0d6119f63a6867c8de31d34379464b8eca192a373c7650dcd1a163b286848dc31d9437846c58dc21b1235ec6e10d791c4e39687128e671d5c86747238eae1d52185c76d06151bd63b6876a8d731db435c46eb8eda1cca36ac6d50dd51b9636a86f48dc71c8c3a146b38e461aca34ec7230d391a6639186988d371ddc372468f8eee1a3a324c7750c9119a63ba869a8b2f1d8c2cb46678eba165a28cc74b0a310c2e371830a807f19a401f46618cce00fa32fc661007d194632f803e801b1944006464d8c9a0032327c64f0019192e325800c8e331e2c3be871908b540f62f9903c850f17dc143428f8bee0a3a144c5f705110a362fb828c8c0b17c4302460d8be21832305c5f10c15115e2fa845688b717d422d44538bea114a22ac5f508a911662fa84588973128425c44bb894212ea87bc03321ed43e601990f8a1eb00b487a4239805a08e286bc56f21ad43362fd90cc8caf00c432b50b38bf242ca81fc033207d13362b884cca203158483650718bfa41c281dc5fd2075133e0d784ce831700c40c5418f8062063a0c9c03103250d1e0198346868b00cc1a2434380660d0a1a4c033069118de2fd86368c6b17ec31a46398bf618e2319c5fb0c6518ee2fd863a832300c40c84fdb80623f6a232c5fd08c9118e2fe8462854f17fc15344698bfa11a2230c5fd08c1119e2fe84669d1b17f474646158bf218520b0c4af02c10c562568314812f00b404b44d78956135a06bc02f01ad036601780d8813300b404c4095805a025206ac02f01a912fe25484be898312a426044d589561352269c4ab09a5134625584d0853f17fc14f42a18bfe0a82151c5ff05450a962ff82a4a01717c480544c38952130a30bc5f90c2d184e2fc86128c2317e430847478bfa1d1a848c031212143fe22285e68c931924006409385f639c2030c09300c2018e0318534926f43fc112822b126d43fe50a822113810c4e1a384ad062616d287ec52f0a5a01a483950fb9c723c4417d8ed6a1f30ee487bc311068943d60318094a1e700b40188216a1e3150c0b481e6a1df0d841ed83b4a1db0db41e850eb808600440ba50e9897a3f4439750d58946157c2ee817f09951b2686a86c8a1cf16fc2a086078be2181a872c6bb0d4b1d5c35250e3838a3f1a304c5f10c113ff60e28ffc8e0f1d5c38350e18f0a1b7c17e50d38486095285cc24f0b6942c63569092a14b095439ac7350eae1aea84ac1bf055a) (ReplayFast.packedGroup 6 0x4b8e23d8460a407081c1088534a3a3107406841ed81760e6c02e807a80e301c490191d083cb079428481eca5c3007c06f802706ba472287ac3c721e94b7e0cb815102dd4b761e480949907014c03f4c71a5ba31c417d8c82a5bb0bdc17c8c6ea3df027c8f752db91ae0b1446152d985920b3445752d7805e41cc07880d4a5a3027c60750879fa218825b0c4db16c1317e9688cb706a6333a628cc51210e317a96ac04d00d94b4e091821c98a3068c0ce8c50a5a30d6c1ab8cb0a59f0eac66b52cd814a02b45fa52cb80ae025a964d25f0af1318e6318c7d033231aa631c1a7033a318a372c5390dc94b1e53b84dd14fd4b1604e8664a5873fec35a52c1896a30fa95fc0db01a1307e0158027183d4af62d285af095612b421d8439077a0d1295dc62f0c89331e6638497092a334a663ccc90926331a95cc4a9095e06cc0ba445587ea115295bc4ab095a10a41a350b18bba0b2c86a817f21614ad601f86d5063d4ace25484ab008613e2958cc47191a0bec63c4cd781760fb2613ccc119ae1074613405980b241ca957c0c107dd4ab62e28b7c81f303e400d52ab8aaa173436552a98a36148c10c52a782ba093a952c37707a14a8e6b982fb1af505560aa8170a54306b40da84d4a3cb0fd48f2429f849a074c14f514789ae451c268529f898606cc80c49f787c20f7c4fb52398b7648e294ec02f005a050a83fc0ff080e03fc0ea82a6880f16cc83f41d58a66074c0ea8406a3330b34395827523321e3294dc5d90d9548c69188766a53319f434952958bae0fd494a5297a2b61872948c3f525214a562368fec801b1b54006461989461862949c5b308ba3f14153529188da411e30290471f9d4a3e2b68485214d4a368b4905720ed4a2e2e8846d088a4a263029287a26e179a942d04708a54a0e26485e70656110421a5281868249fe06a843ea4fb11d431d527b86560f5c1e5513d8aae128c26f913ca4f344dc2f5470b8e161de293bc7810e4615da83fc46906fa41fa93ac3410bca10d2939d0c90c0d49c61b083b2a143428407f8533054d49be27285e6a4db195481e526b8da61e4c365500d8b924032934c4db0aa641da933d2370bcd49962f3913b0991498e3658511050d49862f4925f8dea1d4a92ec22b03cd434e13c90d2a4b7179426850778a7e41da92cd1d30d95495e0d98178a4ab090433352538aaa0b248fb525188da3f3c927c71f0f06182a282c3330a09493613a82c5212a419e83382fca49708ac17e52498aaa14f41f08576a48f06fc143524589b23f22921c15503151b962aa85cd09ca1b943655233a4661e3a920c72d0ea1479e8f3878ca47f139425c923da46e17a291dc3fd089548e627284b6a46f1cb43b45235817e0532919c7230af148c67e8861ca45f17041598606a45b03fc673522b81f6339a914c40317751b9682585768d170fac1f880b707a919fe372867e87531a2c32843a3875214841d15227849a074c1525225800a01ba345c681019d0f4e372868a879b0f341e952158ace18ea330c6610d671acc11850af859e0b1c1658aa29f7342bc737921508963edc2498fbc8ceb0c6c36a86748eef1ddc7dc522381760fba910c3ff01ea118a90dc66f00dd42be90a844b215e3eac7db84911f79485e2b782df0c7142be90a80bf1fc215b431c90af05be0532857d0af044a08ac90b844b1f6d485e49584451269485686792171fc23eac90a822b044a4444867921aa43f3fec90ec6d705fd486e1ef8928a42f39bc90b8fab092a3ef290cc04507dd485e90a90cf07d608ac117822507de02ec90c92170096350290cc0b71b31485e05d838100fe19e433680731a81485688890aea4270d4433152118a76170415c8606a41f0e6c1cf8534a41b068400f802701ba1992207c409081e16d2905c0bb07e147ae05891eaa41305640ba52078862035a902c04509f5480e34c8672a3fb012c8fe52018cda19e2041c04b010547f604091fd0cf147fe06180ef01a21a1434851fd8cda01ba8fdc68d0cd5426e7e88ffb213547e636c86d720023f4484d51f78bee47d439986cf0f1e426a8fac58b0b2647ce3659003050d47c6120826d04a947be06d91dd018619ec34280d0a3db2904156894c92ef0adc1558976a3d7015c03d51e985c6024417251e78dea17a28ecc7130ee1475e8eb91d8a3cb1744222841ea3c7199c3b34763848e1d8a8f0c58f050d477e06180cea3bb014c04051db8d0a033a8ecc2af12e9475e15d82ad1675475670e8ef5092e3bb28e9c6f50f1947460a8816aa39f0aec15782b91279473635c8256a3970f6c5a451c9834619928e3c2db039e3aa42d482a6a38b16e430451c385420a8c2d4852b0c690a2612182ab051147060e782a688931994224518d8b9a188238ac2db2319112638a8448a37f1514305450f8b1a143c22951bd96120f6c57c51bb8a560a9a3aec2af0eb9463e2b485e506821342387c1690b8612e2309d18f0e1e184a8dcc16904a946862a291a0a36f15042a389b0a36b15bc16d863aa36729341ed8a5aa36309d42f551af853216d28d6c6050caa18828d5c4ab0bca16d28d4c51308a5467e2e08547233d469e2a38604a34b17642e98bd8a347177c2e98b96a343151c4c146ad8bba05fc86a86ad04cd0f9e1ad83e6a33f0af4306477d8aca1df28cec1d50545466e26c84d2a3331bd42f5519782fe)) (q (ReplayFast.packedGroup 6 0x15642be540b856e12e2a04c5e30869501e2b7940585be18ea8d8c5d32361500e13a8a1aa8030dc41d24763855e0b143b1518b8596462a9ffc2af0be20b1412385df0a06407430353fd9ff64fee28a8593050d19ce1bb846485030a04339806e8c93192433553f9a7c63b0a80cc35b0cc51b1e26c8317203119ce3638672a7ef0b6415146b1a0ea45a2118c2310d621a1a9fac5650e654fce1368256a7e300c401984d6a777154c9dd47638ba61d8a9f7c68f01d94fb6444822111314fae4e7822112914fa64d3822114114f8e9f18ed88997154c26f85cf0995492e8b48fe324954f9e17782fb1c814f9626f85cf0bd1492e15d924a8c9f1a7432750b9803242e29f1c2f11c394f861629192a7bf193434353dd89461574399432380320c8c9c75395a72a41da91fc55727a912e629f816909ca48fc25c858f21494f6e29c84e50aed4f561ee8576a48348e49208576a0cf0ab483392468e6f156482187230e6e4f5483b53d98aa6137c9cd53d7a0861c8c0fe857927ab05ec8cd53d3838a08948338286a7a31a6432753cf8ace178426953cda0ce3f1a9e5c22b24994f261158300a78f485427b53c582f6134a1c1c3830af94f0e46a82ad11194f0605c807aa77f1524399430f861e0dfa858c4df2161431e2ab90c6a77b1d441b38fdea27709d40bf913aa777137c2bc5399a7322a2c1368ae8a73309d49cc53b985b6073c1514bd389ca2f4a9dbc2a70a5614cc31d93b58b4e11a28e0c2db238148fe29c923e9e0f3c1c75d82f91c4d4ece36f8772a75b15642bc53a789b2058c25f4a17942e4e9c4e14aeba75a2a341368aeaa76300cc19f801aa75f14a423452698a72136c93492410e1d285e1158221142d2f0626f8bc0a75b09e413a8a2ea757030411e53a989ea06c425f50cba19614cc23253a7844a24e29d2c215047208729d1d29f09fa40629d0c0f305454e7e07982a0a277173c2a984df099644ec2f4539d8a7e07a29cdd07724be4dca9ccc27914594e5e27e84bea72b497c2f35393816a08f20eac1d5080e0a9a9c8c16309814e3e261929f02e143062b890c0a71b073c16c82a6a28741b41fa91430f154e2e0e2824702fe1b0e13381fd20861b0a044c08907994e262ec8fd11ff61b2c2888fc6a70f13949b9c5d326e5479e8f392aaa467155429c92ab09ca48ca869c2ab02d2491c96190d2a7030aac29c93810d92491a9c2c555056e08ac9725383855e071487390751f8d435626e90d4a70305a40df925ca6ff0abc30387791ff60b242ec8fc70a22456a9b6c7790a224db29bac5c309ca4dc2930d2610af1456e8ad86caa48f090c1589246a6e309bc2e985e8a2e714ec8b9530f8a764dd297dc34b25f54b6e06e930e80e3065c03851998b9a466296cd2d925b544f62ed913c862700cc18946f786c61bda935c5d924d54d4e1559370a67b02749a9531f8a764cf284dc2ad21353e3e2e68f8ea60b028c98f51f5814a4c12285c50b23e9475e30091d6a24f17248935379848e4de294dc55525354bce05192f2a3a3037c8e851fd813a47f289ac5cf22690c2e252830aa6cf17849b352e386ee4b8a973c5e325cd48e629c9238a5bb04b496e46198aba1862041c09d01054b2e0d88172a34314ec8d051b78a7646da2adc5d50ab506360d6818ca48706ac92140b181624b2a90ac5e124294df62a78fcca6f715c4048821ca4d70b4c9358fdca6f306fc1698286a6ef0aac1129370a1c30ae411290e1242145ce8b9929aa6eb456c94d537384ea17a2869c5bd21a54dc616390670e954dbe0a58046a6db3fec143536b86e211929b4c5010a1247ca9b3c48324294d960d8823ca6c706d427f53618866035a1acc359015e19429afc5c909814d161559344882b0ef41a4440d881a10542da535d8bca13529adc02701be198a0b6c15102d94d6605b83c3012b04b404a53578ae20f3a003c0210dce198c003831aa6ab14ac29983d4a6a70e3c8fe535183ee320a9a7d14f09ed4d360da873c80cb019c0328534a69702fc1f8534987864d1e05b83eca68b090c3a592c304ad4d0e2b782df0c694936156924ca68303dc8394061a40602d4030533f86c20e4a99ec22b22d24cee82b857ca63b12b425585af0b4a0d1421a421ba3ba030c98e40098cee1a040408009019d084e10d852b04254ce62ac8200a55b152c956533788ca119c201848ea66b02cc04a5333880611d423053318a7648ba7c7c5b9252d363e6c78f9d075e3e3a997c51b0c754cb63369314a65701140a653298cf6320a987c281261e033a97cc34325f20d1a993c38d264b012c992500d8a9a4032992c09d00dd4c8e0a88180a6430c241a5831aa5e7014c979531f871a47f233ac38b0cea4c5a98ed009019d4c6e091814ca6330e741f6531781520e2c0375315809a01ba989c5e308fe4baa988c3ff08cd4c3e3638688a61b012c04e8080a6170f0c984c0b707dd40be0d9902ea60b19b434d9304a60f0ffc2315305871e0c6c005806ea42700ac909530382b2093a980c38f00dd4bfe05f83eca5fb0ef42148342a5f700ac1849140a5f315a4269405d80b6017429a52f7885a036297ac1ab02a94bce1d78080a5e30ff421f52ef86960c2419a92ed86361a6c37752eb8ada18ea3a5c2ab058e1d2a974c5b90c0d4b9e23f91b4a1370b240df909aa19f11fc86752e58bb20b341368fd30d95) (ReplayFast.packedGroup 6 0x14562f09416851b1c6c39087610da6145414654c787ae0e92a62c4d92965530e26f84dd14ed53068418700884700ac0138422a97f0b4444c54bd8d920a1aa5dc09120351bfe2a483610dfd4cfe1ed933ea97314845be54b78e4652caa5ac4e524de497ca595075a0ea438aa59c55707be15daa57c5530aed52b602991fea1ab45c438590d4a94f178c93f5491862e136488e49139226137c48b53db8c8a404a9bcc1c5050d431e29e90c6a2a3155c1ef93daa0130abc8a886089fe71794a4842698a423f320e5c1cb0e9107b63609442839707b40e582690c363fca134c5c703d908c6155825483db07b4157823083db1e343c59001212a09a40f690830dea4de42229117236216ec80453798f16400484a89a0861b0c341945009936a529c4c342698c3619040f6844d0f1a1b0416985d3048e0a0c9bc82e505c607bc13a82691e86120409781251bea38cc0a4900883db0b4c30d8641050607b4171937883db1e2c80094af07fe0b4c30d8283295a03d423184670a5214cc30d86410f1a1b040e582d30ba6091c13a826702f64b4c08a81ed29614b4e09292d2a9633cfc79984951c6552b632094aca95f42544d554ad85ca4de2a55c591209152a62c39048a94f3f2426c9371129952961ef857ca9470f8429e857ca7bf14f44c352818ac24a02938c3db24e105f60be93dea7a311b4238897ea2bf17247e4832709b2457c20b46c7803e4f4496f426b8052009c13543958aee1b1c1ca54a18a520e9a93ac48124e94dc62de9370a93f17dc0df853f0e65527691c926f29370c5ca4cc441082d525e1ed8f66a4df16ec93754958dea510a5a1c3df07c22d0aa49c3e11489523e8f593c106f20f422cbc5710b2d40260618f211e86121c09b84191af64afc8048c82a6f309d479041cb83960a0c1605373888a12628f4c27504d1464e21c85e5207d0a3e29982168463174c2dc937e8397186c32282310b7a161c15482d3048e174ca2186c10506442413a938904ce3c8436b817b05c60bf417f821f051e072c2b891e9042e148c14941cb848e174c16994430d8209a406d861b291e0fac3c58f332106400424a91931fba3d0c28b81cb090e114c20c91fe851f0ffc14745978122085a118c2d3048e4de413a82a927121b5c17e82ff043e174ca2186c104ce05ec37a91b10c360a0c1188497092619142aa8f431e663c6c884926b07d60f0c17181b90ae2085a118c5d305a6091c2cb94430dea1b0416a8275271246c49b9826904ce1b5c222819d018e0bf417f92bf015608c29bcc2a90dcb4de436987930e910a3e16985d3221215ec8098521051e06fc4a48947127e0f843725491868210faa47d2ab0d9652362b08a5aa9171584365537f848e0b4c9bf54898bca15ac269548786560eca1b9c07706e60e922adc4df0ab552169b4915aa4b715ac92d53b588f20ddc9da8c80a9070a1c83a860ca4831394920530f8aaa4c3a9e2c5670bc24f12a40c6b904a951fe151852b285d04a629d860481b304a406c547d86760c52a3dd1cd0efd0a3e169824708ce039c147862084b313742a18258a8f306fc935547782fe1b343608266a2c30d842bb91610765021e0228087226146a63bf87790ec242ec8d45475a216195488051738aaa45caa39c0f521414efe0e29466a4cf13949339238a7430afc9d0528186c24efa147d003051d42862f2928088d303d4234440781fe11dc20390a0a0ff11f483f547189be1322a37c5cd21a141b62aa906c8a33150c28c546d895613dc67446a38d4643c212cc1690e1e1cd412c51f38a9e2df216ac2d50ac607148f9546b812215c48608533043151a603e821c8e5f3fec397527da4fa14a499954678aca0d8484653f586ce4fd2931cfd11ff6498aa32c5610c39518e29c8732a72f05c49cb50358bc64d0c81a535181424d42a30c1590b69517e07a903aa8bb40d4a1880f528b93ffe1648ffea8bb14a4234545b81fe40eaa1ac5e30b6940d6a1a90352861516684d869ea8af0ddc23d8464a07711dc81d54558ac250faa26c5492899514e80093fb1fbd5146323863688d3100c23a8468a89f03ec152853308cd51362b0836123ed462e13c90669fc73f8c8c5544b9ff6491a93ec5e324f9033613480cd0871451e1a085e50ad2451a845c4a30abe05fc8454141820a0502a24c0910425165e2f98596a6ff4da49bf54478a7e1aba843d0870ecd51162aa853b22b5185e32286168977150c25d54438d9a510a2cbc50b0b2e1d8436994438f1a498a285c5150a1551060458068a87f151c15d915aa87b3cfc17d8efea87706b41195021857e03ec81054398bf615bc861543786e24ccaa1ac5e308ea18da640c479190150ce24186368c2f153c15f86169f8b03ec7e2543188ea43329dbc47d05ba03fc9db542f8bc6120c853542d88fa03d49b5518b8576462aa15d13723613bae24a8eeaa85304e4317813aa83b50744ab542785be509624292eaa8474ec48a353b3a7660c12a10c22126a5507e16290d28e6f0bf439b86dca83b21e4a028922a837506c8d8540b84f2502aa0dd2550ecd44b616d912ca4ab174c92a54198bee091c2e991e32361505e2b384d0a82b08949d646ff8dfe4cfaa02c5e30ade50129cac55309be173c9ca54138a96130aa08c48524295036112940ca81f1bd48d8537784f24ddaa02c48328094b269649372a81b)))) (q (q (q (ReplayFast.packedGroup 6 0x1caa583c2c9160d2c4e32a90b6960f42dc310851123c1086610f821895ef11f4a034a9b838a4fd2140c0a5028e0a02488c4db122128ee23d891493db155485b46238c46442a4b8c4db295d233e2ec937e90333f8c8b4481785ea15e2396c5cf0a76137c944470b8a76132c38586048d5f137c26d8bc888c30ddc23c846084d34c1c746810904d11a9e08983a68ccf526424c406580ca040205ec0bd0479033606688ce8c47415ca0644a780be0402181c3af1bbd080613c85bd0bd103361818b070402033458984a70e4e420c88b8622894f2cb41818b07094e188e23b8b1c894f08041f080cd162611ac25343038402033458983db06062c7488b846b21761c94253c97109310c0e0668b13244211f459985d722021e3437a8a3b165e0b5e2228fd4848b08ac863420186062bdc8848b2d0d5e2cbc3228201160e0f7c2ab82d7019a2c4c2e884450de6188c85d8819102e17d41fa91e506ce4364197845b076a030c029864d1476129c12285bd0ccd08061818af7221219145978b2d0d5e1bcc35380cd16260db42b68485153645bc58e91e506560f2ca5d83d507ae27b403e8559044a0b2c100872d0a125032357c0cd16261abc4b8c445165d1abe3b380cd16262cbc2e88fd5147511de1ff92e286072cc423b83031666033458985d7165a25c42aa82bb0ec911de238846d15ee2c74223c0f519cd0c0e5988a9b165e16e40668b13088a0c0c8d887692192181459785b9019a2c4c22291b10ed2420c18185070a8a2bdca16870116390c0e238846d15ee0b5ea168b1c8257173430e40cd82562ccc59780cd16620b5ca6e84190b9a18743c686b90dea517c58e83fd06062bdc9be82a912e228ec2de827922be2c940b4825a8607173430e878b21060d9c3c886590f1e1c1c23583db21de41247fc845707660fe41fd844700a60ce49f786ee819b2cbc0668b3329ba173430e878b21921e3437a85b90d5e2bdc1fe830308ee2c74236917124950c0e2dc83030a82492a066c6af15ee180416b84830bc62cbca2885b905862a6ca168b1d08da0ff4a6f85d304ea1dfc3bc86c10dea42ec8d88fcf0882165406646af85ae53741b083db0d5e2ccc2418b2f0b72465454d87810efe09d42e987070dea17ac22083fd290e5022357c2d72112517c58e42d7a9ba2c1c24086af16622cb40958b33165e2a6c2ec853b0b720b5c57b83030ef23f4486842d78b7214ec54d83e1232a11c43c091730e460b0c16b857d0aee27b410f84d909ca024410992a9164a40a4665c5c9097d1d6623691708d5f2cb458386af06da2bdc1bb8b1d06be2a6c0958b330bb20ff4a6e853d0b8e0f84235861d0f1e1e4437e86590726526c24c46af965a2a6c583848102562ccc2ec94dd165e25c429f875913da43041eb861d0f1e1c8c35747598a7e427c16b82230f1e48cc3918b250af215f426c8fc907c22bda375c15f049d11a607a900e8257178c241812b25d62c1c59686eb15ee0fac29e83610906178c9758b0707be18ec294940513da5374a06874f0eb211a458e47598c4617d47b48ccb076a07e484646eba99a120c2f192eb160e0f7c31d8529280a27b4a6e86eb20e22c741b3940d0e9e1d643118659076a0ecc03e832b07fa04fc7f894088dd7120ca0289ed0bc64bac5838b2f01ce1bac8768b308dd70f7ca1b8b1d06ce50343a987510dd61bd4841845b07e6161c2c685c7293a492e8af8b24a1db120c2f192eb160e0f7c59794dd0b720c0c3c087230aee13642728fc916490c0ea708604825750144f6848329ba0b0c54d83030256492c8768af6a9c311b48b78b1ca1db2cb41128b2d165e0b0c7dc862d0c8e1cb4876857d299b14fc4b850ed87ae0f7c8768b068e5b09d43ad86df0e59492e4f68b2d044a14f49258b3107c215f459787530eb6174c13a86eb0dea1b7c17e82a907fa171c956949d1649492e59785b904ea492c4b846f984da4382181d405165a0b0c2418fb906062bdc3238b2d13da089454d8b2f0df209d436c872da9920bf237cc2750ba6153c39683fd0b8e4df415482fd0db61bd4a4e8b25274e28ea181cb2d280a27b41128a9b0586537429e83e10afa1d443ad86f90dbe40ec59683e10a7a2c74a66806b165e09d418182fd028a0aa408a54df8e8625c2a6ecb2d0aaa1564599940513d901fe025807ea74f16f435c86f523e24e9c9b854db85e63c82a20c1cf28815366079938ca9af06b410e4fc5856e3c423abcfc50ead1936326869301d94fde0e780f327ed52068cf82bd02d252043bf517f839e45faa6ac3f51f9d534e39186cea9730abca5c46b18d624252a68c3630e65503e222940e96bb196c97a84d28c7f0a0c5ae86010c7e09d415782c11e21532e2dc91b10ed252e680090c91f8e14243034b5d83962d7432294cb0b7616f40e5901314f951b6254946ca89f0afca27507f85ba41fa191c54d064550ce2f194328e1f150c3874757857e03ec15285a129721d5aa67c04507e12d760e58b5d2996072c32290b3202609d4a6894cf178e4f2c4db54d19e7e0e3c0898d2aa99f09d42e994cf09ca48f491c54cf83962a24a0f89c2a99b0d8c2358396a14b150c387816921492d7632281cb299a2dbc8098b5ca99b44240e594cb938e4f2c5ed52378a861374387923722695326154937ca8ef091ca3b90e2a82f146c8664b5d8396294c5ae941f1311) (ReplayFast.packedGroup 6 0xbca6f916c98bf4edc62f54df82361d12a6ec52d0a3a0e848f554cd81e241ca4e9c2cd13a552f625584af03de07ec0c98c64a96f027c0558c06a93b137426d81d4a93314942979497805a00c410e54878af2415c9ea4c6f895612bc0d6818e98a712bc256805f00352f060df9482937b2bac5e084a9136e12ac4de84af02ee314c7e284db09ee323a5e0caeb095212bc0bb8c531f8a08ac63793b71782323a9c5c5dd0abe0b449c55485a90a32eaa3ed47d188133661a8834f19b1521666784c718cd51f661a84c7189551ce1c7876c997316bc2ce841698c333a465c84b518c151a68ba8c4a9f8b2f1c7e28a88a33f14bc2d8919e8e5f1c3c3979246a76f06d49f752c197e20e3465852ab8a5a12a428e84ad074a0ca293fcc3703ba30f25f6cbed192e0e2c64d527797ca30dc0ef8c32a49706b4848439d873a0ca2902c4ab095a10c41a351a38a8a11c4305519fa6820a928bad2c1186545b6086810321f901de296851d00ed442e25784ad22152dfe2a9855716fd445625484ab24092f062558bc0a21703e43a34bd58212044c87e4bc19782139426d8bd4978312a42558bc1179543966388c3d18760bd461b506b895212bc9654fc582d2270a7c9c1bf04860bec17894bd21e13da612185c3037e05a487890e504a93d2662e84b519653b662a392e89bf339ac7d984971f4d379624a84931f411836a3d860c9b270abc30546198eaa1cec30c4bd987ea45d25ebc5450b72137c93b910a979b3e8c6c983af1f251cb62dc872c97873eac7cc83af1b312ebe7c58eaf098e13f47d44b978bc6100c4364b8186ee52625b2c56d06da0f5259ac44b15c7178c1fe886c950b15840954a3b8a8212f426d94b70f1d284e2b385e127e126fe1a394ba902f16e429d85550b9a26fc40b82e905d6498240bc9bf0b7214ec2aa85cd2556479c40b878e937f14ec2dc8f6925d124562ec82cd212521b60178033087d1cfe41e801a8ce716a493f439181fe4edc2d485b324950e1e1c883870e6518f620e8de488cb10b406b43ad85f20bcc7a443218aca091c16285df02fe10f439c873f20020eb436290e320d64152113c36d064251f20eac227175e119459a81d524562d920eac465166a089c5d7886d0eae19cc0ea82c3137e0e041138baf17ae191c23882bb290e11e431e4673922a07544df8465166a0b7416c8645142608d41108f0283ab07542328b35044e2ebc436948517b241fc48a41d5937e0e042328b35044e2ebc43681d50eae2f5c5428471057a521c23c8b8107d6525a0eac465166a089c5d7886d01f60752232c465044e2ebca2f89148c7b2e045b283eb1ff9119631e846517b22b8c4df463d8c7a11945ec8b97044e2ebc8808a3b170118f62328227175e45bc5b2867317ae18f488a467388ca089c5d7864522d911961138baf0ce611940738227260e2eba395c40328e511961138baf0e561194339c47d122911961138baf0ce62e042328371178511961138465175d19ce1138673175d2f0e5b283eb07b637e2395c227175e03d448a422982f651a2113c9bf04522cd41138bd917860b243954bc384522cd41138bd915c72a143c5900110d70b249234229979a2b8c15f8227150a19141368fc4844f2f341138b35057e08a450993f7122908a60f78bcd044e2cd415f90b326fa26fc11a8b65044211ac5718efb059618bc76c4227937e089c5098a85284209b45714227937e0ab4435919f17862a145719095058a09b436686d11ff6419c381871f0dae2454114822705fe501416f8147172e468c78d83f5222e124c5b2841f064e4bec789519f937e2a1415685c302d22b8c84a92c323e12f364df8a8517ae11b415e919f0ef242ec32394cd29ba2454a4e82dd179a18daa6ecbd70c8e11b41608f5f293a2452a66cbd9290a521aa65c5f524a216449fa54af8ada191c31c548797b21cac32a9486a93b120c2428b9729aa2e02a4dc5911f9d521ea43860aa93315b41ea54878a8e26faa42c2cd15c51cae3958ae2979b2b8c2f18b97242a2f3431c910f0aa215b45098b81059605fc21e873f075a41944df54778d72510aa31c5890c0d10f62ed843ca8ab0ddc23c8e8c88bb169c22e8632a8a31774a3b543b895617941a085690b6a4a9c26b53fd8942518a03bc077074d2a6e2fb86070f021de49fe8a9aa82b1d2ca699414a7df12ac25484faa5370b4c94d53d58a76181a28cc4a10bee06fc28c53bf8e3e1e4439086d3160d0c4626b831106850a9e2a5864683a709340e982a6a75f148c7e6537f9d5208d221ec55d08793fb61fa85d71fd9438616590e0a6db0ab414353358b2a16342c382af05924a269b4948526da181a81cd03924ae134a941c22b10e943661f0853d28190f4e20f90d9066e09741e980cea4cb120c323916aa3a709d429c84e523a5492e9d7863aa3c30abca6551638c8e433a599c4a122c61d3c59951d3844a15649304fe38ba20ccc2ae8fe2a1ff174487f4b338aae2cca8b1c5f7277d43b60ab81d6a18f173c94150c1816a082ca1d5071822e4cd2827c4d906561452814d04f21813fc615782c922b53f8e26e92649ed315542e687810efe1de439186f51fa215e42f482ef25552f261669454966713949ea48178e46205a581c2af16052cc685d9162965f2b940e58b36965b09d440c433b86760f2a592c5cd28de474c9374b1d859a)) (q (ReplayFast.packedGroup 6 0x21425484ab095a0d140238c87036206d41318c5b199e521425a8ad081e3026c1f780f10076029c04e8c07078631ea078c03b013a026c279811b181603c208dc4fb276e31bc08d8c17181a131c60244fba76e31bc27d811b8236112a27dc085095212ac5ff8c17180a3024131880b15a212d482281b1180513ce01d809d02ea026c60084f302ea31221d2c085062e32e201dc03b17e6021418b85af0b3a105c95b8bfa80772f8401d8419083a112c5fb403b80762fd45fd80a317be05d45f2809b263500ee0ba8be5010a0c245f08037007613ec5ef80a117d64edc5fe810317c6030c06886870de20ce426383a489f705d45f2808506122f846298be301862dec1d58085062e14b428e83a725fd05d604d80a5013e05d49668bdf17f613ce1e183ee82eb13cc0ba8085062e5372279c09f00ae3044606808509f64edc60b84af09524b2c60184b5095613cc5ff8c6f180a131c604826315a113ce042809f00ae3044606830909f64edc60b84af09524b2c60184b50076026c0178047181206b460284c709e61ba418e44f382a200ec01c869d0d321b8c0c192df04de13ca5bdc03700762dea608c09f00ae2fa41de8c1498170efc5f4c4ab095a0d125bdcb7b01a10cd6184833496f71a1c378833489f732bca5b8057805a015c83940f1a56e3052042c0f1082202121d2cc6f17d10e7625484af18c64b2c628434fa65a197a099c0b5012902360d381a5191d021604280f1011a0e74663408d826602149db808d18ee124c63c408d811a03c409984a9095a0ca495c851d0a5a0e945bd84fb010a4edc657838109564af46118775069e0bec6454b7b895212ac0ca84f8869f0d3c0ef849318b90d3e60f876d069e124c65f44fb989a0212099c0f118160e7427d808d895a12bc017801b25ae035406b90fd011a04cc98e44fb981612a42578c1102ee021425580f1257a1dd46228c23183e0e7462680f1073a2dec042809f095212b41948381095612bc992866f0cc6065427d4c1198160214078839d09564af43ba8c45189a304404280a5003a12ac07892bd0eea307c25484ad06520e041ce84af005a02dc00d8047009206546524caf815602945f54ca59846197c336806f189b2fdc2498bf8988b336465e835d1985308e07180db1845304660884931825307616493809833307465f4c0b998e02125bdc01f003a2f9a0bac0ad25a102160ba8085021e167428e8b7d0c8d021604280f118022dec05b83ef078631225bdc411188a302c6214175810a05d46264b03895212ac27b417581e22c0c05f83ef18320f0c672411b8b4a16bc0a68123023610fa042c0f1010a2dec0ba4c978ab2315e29c924096f703c45bd8b02985b333c1d78cc296f70eac7f0417589560eac81f8c41075e310c25484ad06520e041ce8be5264a19bc1ce8be5013a007425484af082231141a78b7b18364d6c0ca817518664fbc0d18c4a96f701f401792d721f9021607884ab010a2dec620903f185a30fe1de8c48985b12ac81f807d0a4a14b462183d1256e3114605c491188d2fbe296851d07492dee07884a9095a2dec1ce832907022fbc8fe8bf297df0e7405f807d17de00cc87e4bef806653340a64b7b960603c21b9cb7b131a0ad4582408581e20dcc6058b03095212b4194838123fa0e740428beb020602841ce8be317de2f848ee867b0d0a30b25f7c07d187d021662b839d010a07bc9258be903f62fbc5fd8c65824a1d1262bc39d246a04645fd4085873a01f45f18053010a19ec3428c2d17c230fe01790fc985b030c8e8841117ed302e25484ad18860e741948be5070247f21b9cc0b06e6311a605cc0b01e13076669841d1849302e1eb8b0289f7063c628437386560f5c078837309f62c0e08692aa89f730ac27d83d7255513ee296852500fa0f5c1e7851d0b3a042c5be84fb1082016227dc52d0a4a01f41eb83cf095e12b427d80f908da2c0a27dc52d0a4a01f41e784a90956010c018883709f651f2581c10b187a20d49a08b0286e714b4195852500fa0f5c1e785af0a3a12bc25680e708ce302c238846d168220d41b9801a981714b4195852500fa0f5c1e7851d095e12b460583a506e63074420801a983b14742ce811316f9302e25484ad06512fc6317848c873b12a4256839c8f2f480403640f181e232e2340c5a50b5e00bc019843a81e3526420c8cb509564adc2168caf183e3074078802d0062302c6328bf1187e036c04f8c57196e0d44263819d0f2e1ee43288ca50d0230b406180d098af4acc0784bf181e200c46328043196a32cc95b8caf0a5a16bc28e84ab0b3a040c087846716fa52f426393ef196d03c665a8cb30a3a1674885907300ee03c461f810d021e45b45f88c9716fa4d2462b92c119634f444c340f1a0e60124a4c8cb5085a30748858cb30832036c0788c2d018647fc06886830cda32c45f880a508d601ba658d499196a10b460e80db0832442c83980f1185a030c06886870cfa01dc95b8caf00ae302c97991ef259e32c2078ccb30a3a1674084810701e2325c5be8bf118ae22342368882a97b21542368868a933112c65c4ca5996a314c078812f20e6302c652803129323194a5e94e784ca1f7296ac0cd162e0ccc5854c53805a314a639c66d25a9315e0f181e118e641ac62b5091835a082c84854e5841a08d2a71c7690bcd53860d39212a9bf) (ReplayFast.packedGroup 6 0x27ea287d04d0c4242dc38f850ea09b1e444f6918d03a9411651e89730e1e2c9a6bbc1bf0aaa08aca2c939c95370b1c1578a9a8c9f00a43278d769ef3170c0b48f791c8e08c4179944b0d69408611193aca02b17d4a684ff9803a007c11581e48d970abc16486cb0f16400486486090b1217f27f1c2c727a53b8e1669098851f0a3c9ab4d1b8da61e14236860a9a1b030c07647898bb60ccc2ae836707ea1e241d94bff9a1a2ffc776838b1dc52ffe1c78bfe9a1b346c68b83891a2907864fc822112f907760f081dd1a193f6606e87b69f2717eca1a4f7f81e60b74a3f4f7d8942170c120875e96272c4c9ea4f7b81ba033a311c5450c453de61568f928ce716cc3394f698b763f8a76cc5d323d13ade2e0948098bb120462e4c3f88d630fa745c5ff22fd06360df818c9c8f0ac47b44df3805e2f52188c52906211cae239872a9baf03f4a20470b8b721c2a168c2d128a10cd61a5833498230de46084d7f85763b626bbc1972645101604f8c8287230b741c84227880a089a5c0c479170101fe04e807e972f11d45cb4d338b7a506a12cc5bd04b133962fa91a8897316f425c4231848608c266cc5f3250132f62dd9266997317d49fa4cb78b7a502a659c53f24b932be2de92548ec716e43b14c7ba7ce4f8a604c5cd23cd28ee2dd93868f830b349c447b780424bea3d7c38b000e19bc0378005001630223ced3c3055e0aec43d44b7a1924004121922f0a120a1a0edc02d0066076c1e687c11476122c3d98033005a0ddc1e787bb0ad21ee4836878f20c61e2c9ab879f0e4643643d7838707420c5c25b87bf20024084167879d0f5a491c3d244b78a7632dc3db84db0b7e12da51dc7c1005a00cc0ed83870756404451d87bd0f6a1ebc23585cd18f61efc20c800f005a00bc7e682bf0f3a04043d687a5059209e46158d771b9247bc6f94c7ba08212f430e87b90aa217949f84a3b83b60db485f8033005a0f3c2b4838707420c5c3e087b70f761ee43de90e92471242e15f92ac8a17191414943878a3614841e741db8f8232e428580130f6228ec3d7832907b6076c1c38c7b091e32cc220890b0f790e1e3db87af0082003c0088043071e05cc03d879d1a1a05a43d241db99721edc51d87af00260ca43d883db094215842f98041001e00440218caf0f7a05cc03d879d150a3a2c69981db070e1e3a51dccb90f6e1ec42858cbd0f7e1eec51d87b919b2123c8b74cd9806600c402184ff26b9334e43981cb1021331e020800f00f532f628583710a9e4cdca00810b26f932e63d88cb9197a142a65cccb90f4a170488687791fa22a143de4cbd996e1eba65cc7bd0f621734542878d0dea1efc3d28bf70f4a16f4542878d0dea17342858cb90bd609bc3d54cb9806600bc22287b3080610ec2d487ab289e072c3d64cb786e242fa65ac0e301c217aa659c403006600bc8ae8599087532be019802d1efe35fc1d78f7a8a17123428587c0994f375c1d78dda994b01040a6450b8a161ec463d87b508da1efa285c7b50a161ec232ec2bf1f99142e63d846b0f5e153c1b385610be600440218fcd05520afc0b8900d0f4a1e743d687b7059221ac0df850b0a861972645c4911cb531ee019802d17991d5688b91030ea90d3e00e834e863b0c241a5831c98ef007404e865098eb0ccc8f2473b89921cec1d94c63812215c416c913898bb15c42f2834109ae52ec0c4909c98b7029498a4c5386a60d6c7be4c4d8a72174422294b498931744222926e988b155c391870707ba4582620c6f50d82174c137937104ce13649e24c3f87c2445c85d872526e51cbe2e182b1037e063485282ef0e5d30be2d68fd9218530ae156924704f2487a611c24104de3002610cc211c8e0bbc7194c2185f6536a60dc01f2391305606f80d0982307440478068981f141c3054c0d821e042409c4c0980420e2c1a99140980f0ebc7cd4c039806366a602c51b0c69300e7bc81fb1d6d2cce29c8b329803170c8dc4bff871a3b8216ac24305a92fde2208fd497e709043784beba1a2195632a812897d30b341158fd31d692f8e2aa857897c33f4435a4bdf8aaa41da5e0c4950af92dee2aa907720963ad2485cff9202a2a123cbc58d21a11a8e35183a68de31284826461f8c3e445a374c3f524a11b8e29d860a8d8f381c72e84b51c951a8e1b683ee8a5f02449aa937a89f716e494544f38a8e2f02189c04b013a1e5c03f42a5a26e17ba0c6c70f05621a8a08dc031005a14cc294821c822f02dc1df83ee81e3082c11d40d3803a0094962403b8816104c2da403582ea00ec01a810d183500d601d8175021a00d462180a301a500d60ba803b021a12bc25480f1259630cc0838c2b018616c42978113054a30f428e859d16fa00d4042831709564edca3480571802014c08b8c410612046c6378c3528fa054406682b30d8d046e25484ab095e242c5df8139031a51f208bc175187e2fa2078c03b02ea043461b80a101a7015c600403b810a0c5c2d7859d082e16942d8859d09e616ac2558313083200ec05480f10236029c63a809d181e42446338c21190e098c0548175188602746078037013616940a68121022e034c6539425185e1a0c4de80c3009a1a3c16480ec89e7046c01d809d015203c460781751886029c63a85250a5a0f2c0918744823703c401d80a9014e31d404e8c0f01364244633802d1842))) (q (q (ReplayFast.packedGroup 6 0x4b7e7118ed705ee3b2296bc4911df14b466b991fd1a3d4b3696680a5015a345a966ccfb01523862677d09d203533b66768d51013a33ea675ccef19d64b32967c3e107be2362675c0a9014633aa966cd01013a355a677c0a5015a027c6774edd9d8e0bc476e52cb892a3bfa962cefb092a3bba776cb4509ca2d0a775ceed1dd63bd2776c49709263bb2676c0a5013e33b2960c4931dfd4af677f858189263be22bfc5810a0215fa95cc53b0b72521a955cec91c460bc476f528b9c464a0677f927d892a3bca937c22b044a24b2351c6a307e110fe08e843ea4db08ac1128934925308ac1128928a4cf41dc87dc225124d3ec6115888a9f4b087c87d82f905ea38ca0e8cf3305f6397a031c1d100c6085a7cfc4fd1426011a731cf9f1cba398c2488e689f3f3e7c24a84971f613e7e7d284931f3d129e09684a6a4bb02ac0578e5c83bf139426d89ba80e7077c039525584560b82693c0a1014e33aa3e1c22b044a1f0a093c12701a93486690862f1a4d493e05b83f09f0b0bd471b4e9f8c8e19149978fcc9d2b00848a04dff9a7a3e146ff804d061219d233fc3af25e619fc19a4e919d2a3a440d381991d3d3a4674a8e91033a3b1a74ac19b0352069474a524ba41e01ea80cc1a92031490610581ad031546768ce801aa45f3b1479785751e812d160ea83e107be2d12152c5b9057209e415292e8a45b043c30a4d35a45a48bc69e83891a6948be1c5838d1f0948b67c08d39071e3e9a69bccf1075e34da910c1a1034a39e290fc53d038a1564112901e867715b423f833a8e530f6c24c87290e4e1bd484194a90bd51c5e222871729a947de26c8514a3d30be417d8f088d9306fc15690950d9232ca8dec27517d1469e8b580cc99b3151c0dd85f106ce159466c87330e3a1e047e78587234d33662c88585208d194e1ef855706ce11b41d98653025114162ae85048ecb0c9426042b58ac2151415a81bf0eca182c2c58cd90f0146d618a801aa25f0fd489794d4a2ff0ad40df854728c60a1a863c4df218d458658e85d91efa1e2a699c4451a6542c629e87230dfa0e4ca488576985f16c4617507f88d64c9280fc5f507c20d8c2be8751210652ac7ef4fe9805a3fa278ec15702e138ee2d085b3082d364e2968525079d00060138009010200043284d0b81764c622f3c5e7093527fe2da89b78dd614d24dac015049d063e0ae818e9367090c1238a2e810f021c1f8457b8af61484988475d84861d724d8c555291926be01881af008d26060ac817683bb07744c049a58ab2155c2a989fe8e6b300439a8bd0933346f41f083df15dd26366f78dfd0aea38024c0ce8703be34b24b7c5230a36525a4adc021003e007468549478bb2099a467ce45096a38ea00cc019049d1f4e551824114851d7612089508c07141c2c3860308a50b864ad8947136a1d744d283ff119e25bc44282c305c226dc3e980fb2456119c86f898106ee0aa42a2898d24da182a4adc947136a233c4ad896e928f1d744d789a48ebb233c4b782e10eba3fd44da475d928e233c4b78999110a0b0c17089b70a1e1e2c2e082b90eb926be80f88cf85c2364c4db42b38b820acc467495b88e247a4236898123062692497c15f0a6922164d982e1136e256c16682750c8a3c82392c0e7260d1b2e87f857526e50b86170896f0d9624bc78e89b11366251c44282dd0e4a48544d790b112b5407e4b787d30ead3c76170896f1332269478e89b508e2458278ec2e112de1f4c4cc875713491b2e170896f0fa61b2c4d2907f11091b2e170896f0d962666236846b136a407c4c046cb8d9647dc4d946cb8bea0b844b782db136646d490a895b0bc626bc4cc84a3088a0fd4699894685c326cc90f922d12b609d4170892f110a0b7c78e42e192b6487c14181ef22fe269436583ff05c2118490a927d131a26bc1908998a2ff48b491089b308da11ac8bf89b4a45b0b144ad5221910a488436589a4a443221490f89b3244226641fa922d136a1d8c4ad522da43e2214910922d125e0b7c7ba522d933226cc4d88c3f22fd4886a02892f046a26c41128efaa43f26cc90f91f7910a1c96241847d090a26644d2898d088a535485d872523ee126290fc9b3110a120c23e8999134a1744236846b136a26049be82a9128e090c2de827905ae1ade3b486b704ad47de1ef89b0a3d311b41ff89a48ebb4004864875d0c1146e622287889b27256c0e589b28d971b2c8dc945f13311b2e8f389b7136a1f4c8f48371130211c46c9896f01fe516c86f899905521b2a6c9cd9312b546e68dc852123d303d498851b9a37226dc8f3c47d244146e67e682bf12de0b248f346cb910a46e43c590c90c16175c28085070a8a1b2c8a1898112de48b44d2475d88e211b44c089a519ce48ac073875d12dd479e4a385d70c421e3437a82d71365472612182ab050d46e658e895aa35311c46c9517f93024df415f894713624ddc4b7517d8b6a105c18b8084a2c348ac4c042899faa45f4144513984861cba881c9c307c22622874c26f0ba617aa86cc53d07c216021c1c555037e08ac16482ad213635dc8fb874f0705364e16685d9055e091c3e093690ef2364a868c545249e445a861c0d70285195632a906ca16f04d406a50a581664b72395c53d0e460e0c39944b7856612da384c72b201d179e05685eb0bce32d43845091818603ba83bc22b0442) (ReplayFast.packedGroup 6 0xfbc031841104d204241d18d55280e0a6c962809723d10a6e1d18e1f1aa2025e11289f680c717ec00b8629051218b408a93070822183c1d18063053650a44da80968537448c08a40638bf6018c127837f125d0a262e382bf1f9a045428e840b03230a6c2da418d8c8e171c31482c3177a005c2fd844108161044134895b1b860634073810926fa3f3428e85b5120a1dec1f883eb008a026c05b83ab1aaa501c0c88e911a6226e41448d1701b619dc67dcefd1dca351c68e467789c219dc32f8ebd1a4247d476149b985860a2467d49058c52102c32385c7031a04249be80e71b86005c20882c3177a11044dc9407046a241411a8dd0937317ec314840b0c8e171c0c681091f9a14742da82691aa90636208840b0c8e171c3148bbd002e0454307818d1b1250a44dc80b70d4526e61d18dd1258a26e42ba8dbe9ba336b46e385750d8e49526e3d033259a43947084d89802e18a432385c70816104408a860f1b8618b42fd8d8908961a8c43692f1016e43f487c89fe9b874f3c953902a9b13005c208864707462ef431485c708160454307818d1b82233c6c44dc19b5a387c2ba8e5a9b5b40dc7108e4f1a0a36bc92e876c9b134b146df89b985f636720c6c5fb043e08d410689b9041202e49e7818d01821a8a0c6c3a3031a233c6d683ab079a4be420c8dbf1bf637748f78d889b7f12547dd4dada59e3ea20c6cdad119e063471882631c1d35764a08921129624fc599893c99f733ec7084c538b92130c225851b230d0a9629d82a4977b172420882a7854e130a488d26f044a08ac493892b187e24d2482d2c5051308ac1128921126224d449285cf0511233e488890909be2412327c36d079d05466f58e0f1aba233c7048daf1c9e3954061805303f60544132801f0612193a273c34d18a5138627384ed09c22ef20c6c89b117622bc43c88b909b606326d9cdb31e2e37441318ea49b6736fc6e3825f1b6536fe13082651d35368613082651d39367e13082651c1524462728910920311ac2388900868b02e41a24cff89ee33fc2718e309aa7036c0708dc6817312b485c4017820e191c6d08d53002e191c208942902264df49058647081618bc9be80b9255a171c31385fb089611fc214934f1b3d354e3238d531b4336848f54d53802e191ca14811326fa482c323862f26fa02e4323937d089611fc6a94da7a6fa191a00bc0170c8e36862e3811323e5005e8f580169303260475e4d31804e34c26b6c2252505005e08386470b8e482c00b8411285236846de844b1ada0ff47f98113259e369c7974dbd89fa13dc0d994129b4336840898dab8896178c74f4da19ada191c208911d2852171c90580170bf618b4314840b02263f3429083d11b3f4b3c6b8cda71e4639fc75f4d6d8c8e50a400b8d6d0a36044c7e64d6da416191c0898fcd0a420f446a9d2cf1aa338647c28e2a802f005c05c43478ada0f441e68375068d02e63988235278206b42b7805b0439005e314862d01720fc439893c1291e06d40d68017279e0d14978844a9a9348542b791309a2b480c11a4d1184be367a0cfd2ad0c8d01ce1ab84b5264601ca003c0071e1e002a0aac1a7033e06940aa8e8299eb08ac1128312930315d4792476da0661db406e8dab1c560fc41f58e2f016e0eac99e8d528edb009c3d7800b1cb20fc41f580b707561db46ad400b8042198c337838f2602002c8a0476d8096007433180830cde088c03641e3810a34546de85b5004e0d3c3b681091d9a26040f18e728cef038433b8cf51b8236f46a4801d23ea009432f467781c2009c6f880210ca2197c33b8d1123ea4c346b64d47a67a35c268bccf51b8236f499e8d4899f733ec70b8da11c42387467e8d51003a03741ab8d4687172ffc87280e11a2e001467981091be2008400391410cde002c0378d10800b345c013800519ea36fc6e1838b1b79345e7148ee099e703845ff834f0042001c8a0866f001633cc0378d1699e70384679434f9a2a0d3c6f650e599f6385c6d0903726323862787c66f24490a5614a82c09c0b05547024e7fa1ca08ac17c85b505c23c3c4c084b51cf539a64c081771c9b12bc2da4155832a05547484e2986a60d6c7724e05834206a473b4e0387c2237a6f8c2f71d9936ae70885751c61369e17b82fb1d9d348e6e38f091e623c8c73f8d231e5a009c06d81e306ae068c05294729b3b371c7988f231cfe348c7968df1004e036c1ab81a3014a0e3c1a74d55936a040263bc01f096a0d5c95a408398ee19dc0414d478cc6012c33793009a8b41cc69dc5fb0b6a50e44db4d31805200946a34cf38f5e0bc424a8d310c5e34ea13bc0dd04ee33ca681c69502dd33fe0d081a91c1133f60138d4499f30f5c81b8e2f19fa38c49978e031c520e3433784b522890c7e4ad83d719d640dc01f86630daa19bc7348d0319fe0c7c3d78cf89a07340c3d78e4c863f0c7c67fccff264e3552467c8cf1c0933ce1eb83a31b5633cc6d78d9d1b4e0e3425a8a4a863f12d41c4831ea66f00c40d68046a65f38bc67e93271aa539a67348d5d264e3412996c2350e620b042b781ad039e0b6c10e5323a28a19ba67bd30d23ba33da1c5c38b262e1ebc33784e9228935160128d44a63b3ccc1788f6ca6370d4c33a4d1185ee344298cc0dd0f5d138e27784e909c62ef298ac031008d3b8677883571dc14bee1ef83e123f9)) (q (ReplayFast.packedGroup 6 0xff40aa8131012e00142098411021a040c00b862f0c5a018c978814d0e8a191c02280bf01664ab49be8fcd09fe148429183d100d2052c91393b9284604b403980b905ea48ba0a5c14d008a13fc20985fb036e0d12096c00d1dda27dc112812c802f055400b819f03e902e64678ef0802f001404b813102aa112c2f18413021a040c989814b08220ff42fd814d0e8a191c74f8fe1008a010405992ad26fa3f347f28429002e45b4290852325523e4c034809502ba063405c41f584ee4f1a0a5c14b0a2907ce528846d1491077611582251241052e21492148263052c241844a817304c46d980b8836f102c6e1415988121eba0a5c0050296025c323844b0bc64bc4a02823502b226bc8178155255a4df47bf84f707e2425c086818d1dde49540ee8d5d1ea60aac1128924831b2d14006899926ee27da0acc0050c8e112ca02823507fa178c436936f0b8e17ec0aa92ad1f9a3dfc734851d036e4a9c7c94155821e0012098c10d00e604c415582b7019a137c4ba41319e620bd477840739a5a3d547438f4b1ea23b3c0538072825b39dc76a82511d8d02e65158a25143a286c50f8b331391025e04b92f70171049ea6184e514e902e604b9207089648eca534097800a047408f810f26c23a7a04ac01b21520c5202fc46d08e22d52015c12d1e2e0bb47844005800a119401580050bf6025c208805f25ea4f3c209840b012a035a02fc1b309fe172406b83fd00bd025e01580050bf64854209840b08220c7c04ac4330c8e0564734402b800a1044015841301ae10c4153934e80570254002840b082610449af86290bf6191c04b80d5024e0b7c11a802b26fa04549058d711aa100ae00292070a2a10449af84130c8e02543168629012e035416f823502aa17ec20582dd017204c4093826901ae106401781131be6183c01d86570dd626d401581b70a6a011c1af809b031a07cc1d58cfb24de34fc6cb91fd261a11ac33d8f951f061b8419a41f3846a2694780925524de128429c85f50aee1d447ef8d3f1b2e07660ec81f3062506364ad823509c20a2470f81470eda19ec0c6838106fe0eac67b8d6e831b0d3c63b87b71ce9025e90383d701aa04c416f82dd079a025c089937d1f9a00344fb8eed133214dca0a409787ae0e8c77680971cd902562089215012a314c27b40958822001418f8433262618ec28d8529012a485431d856f0bf6102c20985250b6a195c1f5935f1d3e044c0c681f5258a0a2404b431f81ae0012144d25504560894272893483c714ec29f93de83431abc5e98bbe812b0e9c1d0807907dd00ae0158029004a358a002c0050bf60254313862b0822104c20590ab0c8e4bd473484d702b1025604a82890822001404a921521b6447432341599b7a447204ac0050826102c20880638c5217ec734805f8c5217ec25485b502b2191c2a5938e802f05c49048e4c800f24bc482400580c600140038da7063d001e0028063002e1044003809504ee112c317805f1a4604b617882f71e8d017e1d1831c800f005c03186270826102c2088005022a017c85583a31c92001c04a82770a2a33fc0f183e4812b00140cf40079c9639646808e2b1b52001c71581a11c0d017e2fd809b19d6017c230809480bf026c01a8ceb0b6a00b4096805f25ba129c12690f523690c7e225847f07d50c7623f8483259d05461f08952801b0f7ca49400580c6189c31780170bf6191c2e3860f0822130c0068277000a1a8c225840b0212010405b848308fe10a487e83eb0a2a16d446783a706de05740a88edd05e60bec78f4151919e38840a8925484ef42ac9a741e388fe112a002c017001a018c31386470c1e10441d18677125e171c261840b021242ac28a8155000a367417d838a800b191c2e3851502aa078c49785fb09ce0c7c17d8004801b018c323860f0b8e005c31786270c560afc20884c308160424225847f255e4d8c00683a32156130c18e8d531b3a09dc042803518be31bc6648c1f17ea31440054277a156145411a862b0c4e18bc13b90c12852233c1788f6a863b08d4261862b0c4e18bc776831d218209dc65682f1191d0c76a1492ce84ef17ec2da8d3b017226d4299837f08fa4e92006c411074642ac28a82350b8e130c67f903708160424006827707ca00b41e38c111a8900361d1895b1cb234047038da91c961b1c6f48e53071e009c442804d01860c2418e8a4b02ca00321f2c3e51dda393c6828daf263238c23d7c0b9065104062418475020107d61f5890503ea386472c8e5d1a02381c7258073871e01ca0faceed13ee391471081f51c1d055627b8154863f078c497831f19e5138e71e8e2b05d238da0aac15509c62ef476341e39372354a002c98106a61ebc694857517fe00140f18c770f5e3422679cebd0f5e343a5dec1551c0926e606d80e11b7215d46e5431f925e0014679400781ba0e3c003427799fa33e413b831e925f02ac9664905a59a02bc0538d008edb138c270866280c72ef40318289851204246d54677a06e36b46e385751c9634046d480a70ed90a6e26d84e515b90a2690a801708220a2422585e326264bc431d90f707d6146c1d34289802e104409e921509ee0e8c0c68dc109ee233c04b418d846a15bc31d85e30895025e6df8fa880c72ef400b85fb0c52191c2e38289031a13fc27b934f008a06d40d784ab08960ff47f9833f2056) (ReplayFast.packedGroup 6 0x153c06093131fcd03062fc823500c3081410785348077050400392af031e4c4c32183ab0ef6030401d930b266e425c1c5403b800e4abc3bd8141031e00ec1b680c1086600b41df83c501e23acc7e4822725e24cdc39e85a30b520184291823502c2023c00d40f18bca425c95080f088674c4c321836d0756001c219838b9d663f241c54433868215a41ea4141800e4abc0c7803b09020504213c091046905060a08142869b379c7388bbd1c01063e0c780050c85063e00392af0ef603040c7909700760eac1a68eb31f9253941c5c11308222efa1b7c53b26761b8a1a6c10f000e4abc24083ab0ef60e04a72813b0216317a01dc0070ef64abc1b6842d086200ec2fc854f046a345480d403b800e4abc218842d0866109c3bd836d069a08d480d803b058219cc637874c8077166c2d0803a869b001c3bd92af06da10b421894bb04690a9629d8297a0f2182a10bcf8125de3e320e8c6ed06710576489891a82ab19b462d413181864afa049d061079901a62d689b6800f01a46758007095212ac467946c80db3e9c7cb834d0c5901a600380d5021e01b403480930262044c26c8ceb000e11042088d3511ca239c152889e8263044c034806d012633ac2ba8007083217b4084872f089a0e2c06d898d009a47fa049c06d00d233ac003901301262c4c0e8409399d6001c08990130716139c20884951a6a04c47d6406d920201a66758007246a01a41f5920b07e2404405b821700da2ebc80984a680db085c808918f0126129c80988ce80d3044c1fe84110826147c0348baf0a9a40340aa83a7274601041b785e528c101a60898411021233ac0038fc900d2463c1d5806d119e0f0c7e040699f92104c20883fd0212044c67e8ceb000e0fbc98480410126233c28f88dd0bca134c2da84d102ba0b049d8836f052e01a2589c4ff162613da5ded1ef1b352ebe27b84ff24322c4e0d7909693671554589418f835a063a3e9c9b30fa526ae29f9020870714f41c147658a7652ca19dc3750675065e2e4876482db065c0b6439188fa0e421e9c59507a524162628bae872b14f41ca473b8ab24f5a363c55d0e7518362e0860c8b07154c5eb43e5870e10a41e8406d920a085c4d5806d1779085e69e8eff19ea3652003c113000d052e88491ea800f043c208814b0212085c67583e5000e160c26c903b1a6a10b47de805f888207cca589399054a017a003c1090296085c2088ceb07ca001c294ccad1f79001e0038d35207610a463f943d24fa34d41158cb087cb043c0a5821719d6404c2c184ff09ee06bc84b83e5168a003413c94b0842f24bc0a5c10902964d2c1f883eb008202dc2408cf7027610cc213843121fa104c29385b519d60a4410b90cf05c5149e293853107a9052e2088cfd0c8e0e04087852926120efc7f48481032a052a294c10919fa104446e8647021e147c67c81b719ee14a4219842d00760a443638c508a53042467e8413082206dc323810f19ee313c09d85290849147e28f8531074d33f6675910899f70b641604cf98906433267bc139085a04fa679c12f184133be76f8dc504c23b22610cc21255533b624083cc99d700143224c6f8bfe46ba5e9c05321211386130825f1b6901b66378bd309c2014c8ee867904560bec336806d1a5531be95182fb23fa34aa5decbbd18dd32b673784951f5531fe7198e231b62395c72881a51fb131be6af91fd1a0d052e7378f431e063e1c7cc80ab0295317e6cc91fd1a81122e245848f18a70ddc9884b6192f218fc4b240b381662d825f1cc7f20962f8a495c225045624aa10bc57126aa33bc0ae821698a30b8c09f4c11857a0ac457e4b43a1024c420a8c999168600347bc815125ca440a603c5390a7e0b825e9cd81071e33c25dfc8cf1f7e350c7c4933d1b352ef6683838f1ca12dfe89b8fd496d7044c33b4b6196c22d6a39ec1b121d61cf22c1c58309cd2d8e25392cf1f4d2d5e05180af1ae5077e0ef82e081273d140498f048c73029c0548ef28c6f18dc31c85a923752d5629d933b27a924164828cec96a30a0c0764b339e3a14d253ad2f5201927de88f88ce937339c47768e5e832318c40c849ab9dce4b4477f838f1a3d26966038fac93030dc48c8495b86da4d5a497c411074524160558d268aeb379c6e285751bbd240620881130745237628d94a0910b09941318f208f5f37546db825f1b991db613693528e5f129c27342a7854e2dac26f8b62854f017c23682a68dd720c4235885a8dc311ac4d546c7a54e093c0af82168d5f083404c46779f4a4b7a32bc8e509be2382316cdff1f2d17be4678fac8bdb347c6a185751a71160e1c5849507c914a614882c083a34a2c96781d08a4b227c701887d0e5e2312273cfa71dfe15d47df44e3a3fa35ca270c2fb1be9130e0d99156894f2404473846d11b91026937846b24cd0f960e88ef2871740b4711420b8792082c26b434f8aa603321a2c46d21a10cd668791fd1acd0c7e49b846d24dd0c461b6902485df3aec6dd82631d250a9e26f8b5085134bd418842778a3a14b41d041f585de384a0dbc51d0a5a0e9a0cfc29f2339063e104823a831b4fe463d82f31e35055635183a2829703843db413191ca139446f402b8056138a096c1ad031d02e62de875f29c502ce27284df16ad025e1368ab880e717b42c185ee80c706d49c940178aaa2dfa002c44b0bc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132616484c883bb07749f54b33944209d45334b2d801a46ca589d2c703a92b0e0ae8a5c943f495c0d9854d166527de5a983db16e9274e13c8f36939b11f44dec647242d26e624294ae936f09b413c8ac283d705a42a181ea8d8706ec2afc5dd0abe1b0a4c6c5cd04f2090c16492632439187e1f0861e928f251c59f83e116e1251e1ef91ca925f137c09490570ec913ee87f84fb0ed2141ca60492da09e43fa489c4d906561454066490187ea3392473c5bd21d123762e685b917d5233e2dc92868f8309e425c474da0ee260a39ec22113391cbe4968a09139a282c65b8a068e3324ac50246ad89be09d4165913b0b121ab2376c2750dd91a6634c8a2304ea29c2376c2cb05f91b0e0bf82cb048209b436146e18b72170453346cf8bbe2fca363c2cb1db510f62dc8b2c876f151c3be422986661c1c1d883b7045210f2357cf210d3309e4538826d1595164e0df81c5126514be4c281cb12a501ae929857d00d60d7ca6344cba9a65032146c5850519106e162841a89930b3c4e944598aa6137c26584c902f60cac297441b8b72106a146c5910b16164c14684588ce71b3c05a441b848e106c8f040b9848602e220dd3ff2972106c35f8ed88caf091c13a8fe28c770904620462d84da4382200c4012311180e272870e8bdf2f8458e45ed8a7a31122d8c3330d8d0a362fb828c8a53169429441ed848e07b44a345ad89be4ae22d3c3d70afd10ae192842a8b4711f4983459b8bbe091c3b045758f8209b490e4083804a020a2a0c09d043514c613c826d117d119e94984668a5316742d885af22f9149643d82c510f113ce4ba844512d50056967801489cf01340298cf088e711cc77d42e9801e00440eb920e83eb0ba471a81f51c490eb61d68ed705da3b7a26acbd325324772004c2611ef5000600480010ca219ec00191da892f125c6c644d19f66378c20e8f96892f361c24b8d5a88e73bdc2498e1e88c74bd478e937a887f4f443708cb08867169c20b442f9dd647542178e1888630dc41bb83ea885f124470d442589be0332207c425081e12442498e3c8857148c9c7404f80a2013c3994427888a32f202ec53500ba43b2212c40f1eca125471f440f9ede3d9c24b8e4087cb173491885e8869b16ec2f442a7854e0d321e3c0ff21bd0f167218f7109263dd216bd1e305ad0e8617b82ed210e17aa1c5c5c113650c7618e8df886df4004864917e869b399c7d184971f5d0bae1ff848b08c50ba61a682eb05d238421a6cf0705ea385218ecde51cca124472f42a7854e322c73042a7892612547ce42a5892e3cd214cc3670e32519214ac3670e32522a148cb0d07b62bf211cc483087e18ea113c08518ee1edc62c418d98f606347174217810a0e3c1c48bf4842317341648243292a3f52106d24720064632104c64726fd081e05d924a834337646f384c71b6d063e2368b5282c302141ab834b1985057613a8279143d0566016803307990546a028234826711b4099414b85ba50ca0a1cb1f1412438c56441418c16180c304409988da0262099d3350592143c9df878b08a6432460740b5858e4de204cd07b210a182204ac6db05fd024e3c5850e811f13cca41854105c1005647183db11dd001e00a851d000e33ac1494007802a14b428e8007010a0c5c1d084a9011e191ca3690cf1dda3342047c4a90956190c668809328d9001e003801520d60aa404780050552001c00a906b0c8a023e957877b20224edc1eb8085062e12a4255859d043e433c82d89bd0aaa33a463081a116aa0dbc2dc846d174501fe0d891568077505c30840178a72498200ac0150bf200ec0038419057e08d42e38ceb202644249b1808f2182052ca4480170756024403f842b0852109411f81591a6a02cc2928216811f005467585c70c22148428d803b07ca005e00a8ceb0b8e1844290800720264d8c8848235057e00ec084931100fe10a492d8017091a0c742f74017800e4d8c11a925b0822044c0878ceb043e0aa4a0280171a6a26e40a880b31f5901fe0878ceb0715017e992920100fd0056003801500be08442158429013200b405a83c727264cdc0d88235040e023c16085ff02660a640b0840f012904ce01681d30822025204cc015042210a402f80070076042411a935702360b040e9909c80bf001c02f8745002a0eac01d82a90882106404c842d085610a423f84730c8608d4106814112b63acc14a834d094e195c0ae83e105490266003805f0e8a00541d5803b0832191c11a8571041a08241e683d1212e10c421785210a623acc160829505220d3420789f680bf0054003842700bd024e1f080b280db4c7472f405f802a120401d8ced0862017c04981050285017e1138006802b191c01d8007042210ac02f806d005a1abc11c911b013218d400a8b43091901b6003803b0422017c215842d0c8e0ff420c806d021608d416080fb1d52063a036c7450c8e01b49678e5f1b1637f46ef8d5300a647fc2268b6280db2eec246932d125d017e214842b000e191ca2f83c5016a04cc0318123266e13544808113082201b469a82a700bd0f16084842d021e001c1138138871700ec294422799f608d2108c03b021e191c294409984220262107c56f039e04b410e418f891a3eac6cc92fb1a8105b62aa92e48283083c10484d681e31a640b640c18a764164371403b800e4abc3bd836d0076) (ReplayFast.packedGroup 6 0x2d2455393cb12f9187e2dc86b112f902e62e780b88c0f11b4157910708a516d6654862f19a916be29d92908b5727dc1f083df1681132685784c88b4b170480582bd28f516762a386068a6b0b3443c452f8c7e28ba296c557211914760db88bc8993132428e408f8b26091c047452b866644ba294c81910f914764f082c513e912d616688b6895f06e4295853321464ce20f3c22b037e15fc0f384d9272112b651e8b150d9e2c9a255d26f27d112a683b90fb0e99119e297896688bf0ff4a04440d965618fc56c4001800227fa1e9c001143d0ba600082e880bb000402e406180020182103c001040d01a60008068874b0004745439d80023e4a032c00100c90dce000943886a7000420642f58002480a169c00108bd0ad6000853484f700042da427793063ad44a9423985b22862105c20b03a9089e94d8ab8818315540604191800217ec0c840fd853e03f210bc5c10b7e292a108c1cb15f1082e5d98ac903962c7a0f9d0c7019907462a994708173128c26f80b8836f09d40ea419d91a60b4c45f4177936e2cca0bac2ab131905ce235861e82c31104239413388ce432a059c5e3047102361578ffe810b0abc099407785560842038c2ad1aed01662c783d280af11ac39440498bea458201ec53d203d00a62b4820a801711c415a40018b3a14742968085062e0004014800b021e040c0868b7d0e8e0e9c3754029800214742ce803d0052043c5be403d8002021418b851d017e04343514029a2162c0c0058001010a0c5c25484af04ee043c086919f042e32c40bb81f31822209a005c001010a0c5c296851d021e040c0868c9d18620e9c5fc82f5009a1dec66494df262e309433580c30d1a03b41428cab18ca336a000c085062e12a425584af0016010c018803325660004a3e8c4b10ba05cc8ba400180164acc01980310046010c257800100520e041ce8171044d00a6014800b095200042d28041010a16ac412846b071e14a422590eb007a085c1f78be72022120425a88fa807b331c005402980161a0401480358832112a000c00b256600cc0178035008200c40428cdd1852330c2d780db00020eac1f68381073a1eda000d2b3005e30a40168c1701b600c4635803302c200d4011839d0002098c6474029a56600cc0b0802f006a00c40118085004230946348cbf19ba036c0ce8309098e0744328400b810a0c5c005807720e5002e01e80292216015c00580850a3a167402c838f00922fec5be934917a9016602b803d0052442c1d2851d0b3a01645be8115299a129a02cc44b083202146458bd507560f0c60592ef198100f61d28057001600a42258419221614742ce8cd702260eac5be919f087e00f4024c4a9095611c42358bb510562eb201ec59d0a3a2df404292ef03e6304464c92b7193d00a602b800b0052085c059402980ae442c042851d0b3a044c5be919f087e00a46218c3d071230440f940298b3a14745be849512ee326a005c057074a021425784ad0052112c5818c4b02ea006c024805917fa0e3c037866f0dce00f4670877b256e10b463e8161183e0234005403d810a00f406d831b18520c249028cc280b314742ce8cd702262df4650919f0f3a12046704029874a015c04284af095a01646258c43276e44549f789af06a60e2461b8195036630d461d8c330052442c00d8049036e2f9493b800b00e209ec4c241b78a3a16740898b7d24fe32c202cc059092a333a02cc175010a4edc88a93ef135e06540db8495199a319c6438bf5256e00a40708058836f044c6384059995a002a02bc3a5010a008418b8c4702ea211c66e835700ae09dc0db844b0176016420c8047186206541b98c25004e036c890813086e710b466d405780ae1dec9584057810a0e944238cdd06ae0c5c254851d095e12b42ce8cc90036012466d92b7197e0c2433a8bf90226015c5be8c9d233e364c6098177075e3d241b94847a76e4ac2415c4dd17491a0634092b3006600c401784ab19ba31a465f8c1918f5209625484ab105e20ac26e88288b5f00b40198d93010a0c5c13b92b3199e305c1c48c2d104902ce25584a901662d64a4e8b5e8b4b4acc019802f0b4a16bc25484ab10da112c6138851108e212426e8ce0904f2fbc0428317095212ac5f68c55194202cc5ac46eb8dd611b4238882685eb327464682f518f131560428c55096a3282656c08506960d4c65d4c8b87de4d1c0208bd4844f05d40a38226986f05d462180af186d25de8e7897723d90a3e2b8828e98ff01041f84c7b898e21225b0cb61138931de96c840e97af124c795492f9ada4fb23d7c5b9125d09863d7826117ad31be45e94bf11a112362469229091d3186222898498bf14c444d82751151316645f8445116931464ef844513b1313e62785d30bb22472627c8bf0b9a230a1e7c981079d311671382631c19221675588851ba931067ae8f5909223d5a1e0c3c11fc1303e003844a97e7226448782d111a1067e0ea88bd1232072c46840fd833e03f400d4be18b9a49642f54bd784ca3a825dfc135184119fe7798ee91ae63b9c33f8dee977b124424a8e2c887710ec186841689c336842708dc886730c241a592ed067117562e685d90ba92eee13c8a9e975f49b40ea459f8b32167c21c4ac3939209e44ef45d58baa2b720aec1ef05c5025e561815d012d2d8e16685d920a6338a59fcd111b45)) (q (ReplayFast.packedGroup 6 0x4c42ef80e700fa04e416180c301b61a3c029809f004a2f4c076826d07ea04de34b801f0392198c14384430d9a3be43818411083e0d2c77341358072308208cc2630089038608c8e971d92097c13180e0823300e471184050cf61a140228dc501ce01f408c82c3027e00e471184652579046601c8e23080a19ec342804501c3371409a8ede808b036c8ef4039936e37147818123023237bc0928edf008a038474b8039006a3be201cc2651ae607ec20c80df083a209c77486890d0e1a7433e8c8300722d5c0c28ef3098a1052070c031035502069218e78808b3c0c08c8def136e371406180e11df2305434180451de6048c6b986870cfa014c5ab808107b60f62022cf03024a3b7c0918d73026e06ac0188044835700249b741379e06120405f89b71b8a04646f780c301c23be460a868307da0e041ec40e1936e371478181251dbe048c6b98009026e02fc0704137801204dc019936e826f3c0c0918119082219fa070d315008e3a5c10981fb29cd011674b821303f61f92004c009143e37ba004c0e1008a0a141c08009026e388c0868d1f08220e8c1f781170756138a09bc0e1008a3bfc4fc927c801300245238dc480133b2477c8285070206d471180090cda316c5b58d1e80133b241428381036a388c061802701ca065434180091ef63c0c76f8263026e3a5c6b981af0356027c7828e7906ba007c32f41b581860f6434181b487b319b40868d1f264a0f62142cf03050a388c07080451dfe15041f6927c8a83388c1de9280850b0a141ecc9ff1ae50a1676489b71b8a03744f08195008a043468f8f03024a3b7c67780090a821a0c34383ab0cda034c1f6932507b23bca070cec9143e37bc0708e23136e371406189f70d061a3c4bf8d1f1e06048c0928d731dbe014c08882851dad25fe7818ec91dd203847118a1f1bde26dc6e280c313ee1a1c33e897f024635cc04e91dd25e60eac97f8ef293ef26dc6e281b5801227da070ca9b1a3e029400e8a1f1d9203846f7897f1dd206540228eff15e235cc9658ef307da0eac8fe91dd0cf6484c0da8f0495e33b241788f03026e3b7a54dc14516d5287e54d8a1f1c452a6e781812f028a30824bfc97f148f26dc5df8f0292ff3ba44bf8f031d920e0477f8dc501ba388c5238def153635cc09b8c20953737140ca809f153604c48f78683075649f433687b718b63b9c6858d1e953737140ca841d1df21edc2088ee6948f33cc781497f92fe287c6f7497f93fe35cc6e283811d92030c0298f03024a3b7c00486830cda1a3c992828512fe347a50fc1191e0527fe0918f0293f340c47814135826a3c0a4fbcedf024a3c0a4f0c9b71b8a030c0818dee936f035408f8f02931b06541a183071d2925fe0888ed692fb0eac8ee497b877a4552493c0db01aa37120dac1b5028a249c2c0cd1f071e3b9c2088580924f06d45b548cf9af23cbc1d78f2690db329c6a548478376088c39d482b81f62d0a142c2851a19209e0618265019d077e11581de904b376c79782631d5d1d1e6b282631a99118622281d488bb15b49da845d08c11be626f84db16511a8e65a827f05fd0ede2f883b687ab233c6bf439d87fa171c1ce43cb87aa493c1e546738d9a4252246c48d26d516b615781c5153616142c48cb90ce5165e94782dd0b520afc9cf445b85921bb213bd2ad05c107b62a985ac83c7116c073822b044a249c0f6898904ee0b7c10f81e3090a0244a35934b027d078e115821f044a249c0f6898904ee116c07381e312ce165c162895283c750140f082df0722073c26693b912fe25ec15483f52742261c0f1925088b708ac112892703da262413b940503c20b7c2b7821f0d46259c1c88203099a25fc03e897b07ea155c1b3845b0e3a1c1c1ef83b48d4708ac112892703da262413b82df0ade087c4a982c50b2e1214a359411010d165e11581ed131208944938277280a112c0f082df12f60fac1ef8c611ec909de115887c83db08ac43e822b04ee259c164893f055615541128927043e254c2ec826d24d607b40dc817b0b2e1be213bc22b0c361d1c4a982770f1a1bd44c286a3103328ec17047478456261c49f92110ef23f4413b46f984561be420c906d0f1643242318987242224fa37cc22b12f60f7c1158225124e0784a02898907d619144a98467059a0b647b646a3857e41f2231d0dd0d46118c52781cb1439118e23181e10bae1bb42eb898522ce21aa376c2430556510c35c85bd22ed1a8e23181e10bae18843c686f514623f5c57d4463859a0b2416786a3152106c623192f503625122351c2bf11624fdc4ea46518b721734a22461f84da0ae42e092e505fa140493986d883c3291c3518b4d05721be45a7861f11b603cc4be900b0f0a1b7c32889f903c21bb45a54651a38e19445a5461f969a2bc4553861f16951be63518b4d148e25f480587791fa22c7455346a3948e1a8c37c8b4e8e532f049e446a38d4627e43948af112fa236c5a5865120262a9ca0f8b468e530afc9fb88da8df3186c37c8ff515e11be65a582c9041a25f2351cb490ab208945a586a30df21ca432888da8e532d2c8138b47154e14e42dd84e525911be65a48b4d154e0b2c37c8a468d471a8c5a58b49044a0aa415f8b4d0a764ba43c286df0ddb1bb455346a396922d2c5789377148d194632386810ca22bc2340c2dd0ceb4e8415f93ae8ca3) (ReplayFast.packedGroup 6 0x433ca028a5d03aa274429d85ac836b06d423683f5032228fc1578a2b058a091c7e385fd0a2e4a120dac46d032228fc15786d30f0a1b8c0ea419b8322021451f4191801a061c3fe819113a207fc54690d7238e1c5475482d306e603cc15482bf0bc629c45458a6713020d14527419183222a342b182cf1fea2a2c454819b14e211b4287878b21921d0c4a5419ba0de1e2c864819b0357111c527419b88e21ff48df82a9078d06460c3865d001a2a2c454839105ba03cc538894b0c6e11b466c848514b9062e1128067846a0022006c94b03aa19140d5819b0a7e064451f818b14e2061c3fe81b50ade0dcc16d912d27720d7c033829f0b4216a461780e7213a293c006830f08ae29749c7871d0aae29e439185ed0aee136c54041b593a2088c0c58a710376156401e8a4f1b4e06ae0c88a3f03530afc323419b832228fc0c590ad14e106460c58a710336401c0c882c5145506468bc8a8b0336062c538937d05520644546894b03aa303c0d58a810bc206a42ac855713a2071452e41a9845614fc0df81b50afa1d4480093fb035106d629f81bf092212542da93c903521b620d5c22b0a7e06fc251855303521b643a88728835317d48008fdf08a20a2a0c8c94b037e06443c590011fba28aa0cdc1d5031629c40cd8a4f06c645e4545853d07c219140d5871d0e3e1c8c0d4940d13a206d42a98557150229742f081c5a84e22a20daca790a32252a0d5c6450336293c0c58a7106c61c044548a67280a487c4e841a987c214f40c58a7106c61bf43918393062e447426c90d90456252a0d2c71d0f1e1e5c229419ba2f22a2c45485f9031629c42fa894b037e19140ea853f0456066c52e83670aae0f7c2be87512106526c7ef419b929607541158187090a15b41b68efb14560ad411a8205058a3dd20c8c7491455062e32291e7115101ae2aa853f045606fc84d82ad00e21d3c0354185886e167c1fe91932295060e1548ff682e3178c1fe85c70076001406a843882d706940d4857882bf16f415b9176827f09e491b401982be060c307854f02e200640b5810f05ca04fc3bd8c208307006428541718032057c00381d5088205ac453891900ee23420afc0191fed05561088b688033171c2f1801926fa4ab40aa815d81aa05720aac5c708fe00649be83eb0c2a05545f892ad073a05ac20c8429269e001445e8411030a06dc9538f1b1e2a3c5c74c8f1f1e26131c1c483388033171c1ce85e3003218bc884901302e210a4607914f03aa404c154823f02bd05c685b815c82bf243c453888904b2241a00cc5c70bc605c4315860f05520e7423f816b02aa17e40c18019117a06dc214815e830b0b14468415f917a26d412792a702be4e9426b8bf2803326d400c914b021e093c953815f274a0ad4637837f0732103a0c1c9b50032303c8a5810f049e4a9c0af93a5056a08d41bf83991ada10ba0b8cc050c2105ae7fa85c7057e3f94317861482bb0ff421d4155a60e11d40a7c6450af504fe1728c76826f173422d41358b9a1bb208cc64721ad044e2cc8432806b00d46bd40e1926e002201ac035006200bc3a387f0806b0044021803502e2358201ac035005e353406e82511afa043c08981091abe33c46a78d9509ce04c48ff868308d6055201ac02f1a9a00cc6c1841d006a3642040c125194901f611d80088073107440340098072388c004807d1dfe4b5c0408efe81a31e1c1a440818072388c4f08ec9136e371406e810d0206347c6f7804d010211ac781844b08320344341866d20fe01bc6b9930b0c71020600480391c46043468f81031bde01344f080ef0d2610443388ee7262e01f691a8ef280734a04781930b1ae600e468f80251bde4b0477c8009021201f476b805f03de0eb420986150826102c3ce819105cd01f677f8581007300940838dee804b4b0477c844b1dfe3c0c9608ef908223b9c0128d7300a600244938419085a10a46e28ee9018603448ff830906961a0c2359128804b4a049858f02801300e47119281004a35cc0048fe8804b00946f7807d025e3c0a03ec0251bde00e471181090759009607080250aca00e47118135148e3714161807d05ba3b2408c86910d0a01141368275010228fa08cc0391c4604d45238dc5027e3b2407080250aca030c161805317a603b40409023038a3b242b280391c4619dc17b813720aa1aa4841900102323f1c3a58a20826f00e471185651d920204344869d05ee19dc0e280c304c6066c09b874b050e4b6c5108249088a060c9658788826f3b24368871f02ee046688b8c5b0226347a040c045048e046417b9055211e4de2012c0391c4604d45238dc50186036c16180e103de014c04f802523de477410d84d507ea19ec33c85df0d0a1a3c076876d048e3b2408c82f704e23a5c09b808080fb00e47118135148e3714073807d027604fc06180e103de014c04f814f090e0eac8ee867905c61a3c5a8414f8072388c09a8a471b8a039c06180db058603840f78053013e0094004844d19ce2f4c26a91ff0d221a4c2b286850d2e01142ef8ec9023209b41388e970316490c0a78e7902d6007c906862520ca192c1968a530d560d941fb8319061504fe073807d0072291c09d84831b8a030c0298e23083204c4341868f01da0a0c09a815d01c33b2401c8e23080a19e407082f725ea488473c8a471b8a19ec342804504ba))) (q (q (ReplayFast.packedGroup 6 0x4ee02d8001007a4c4ca0282c303aa09d409e859302764f3209ec05d08d2000498982c30ada50bca02805b007a17ec4f78b1f12e62be40dd85f506c615242e383fd211650ec066413ba49a0aac4a4410b8b7211140854121a81e1dfa085d42b2219016e10f805b0123121416f80911a92533ca35405b88ee1214000803d0e9a12ac235805a810f1cf4502405b836e3cf2000c4850ada17ec02e805b010e000486740b7800a11ca043c4850ada02dc08592a5010e504416f82350896016c4888ef71dde124477d410b816e021ca0884850896048415340b780b60fc405b848500b6021c1f880bb017e504416f844b046a0eac7f5815b02c204ea043c05b0ada042c16f81110ef6021a088c091090a0d1a085c44b00b612142b6810b022204f41e88157054d04f622584851fd6016c0ad8485046a112c77b848500b608d409e41578242044c975410b889612147f5805b0ada0eac2fd85210a660de40858207077608d40ab815ba4da24ac20484451f5d055e09d813da696058209dcef51d8235ac68c869908d647f2085c4850896042c1538121068d042e02e848525d616640858b7c82231dd41e5405b80ba016c2f1848522124df4314810b81ae043c09e405b807a016c2b6805d0a9e17ec1b682b50372121485392eb284e0b0c088810b279604ec15b89ca82774f2c13a822b05fa1b7436d86a50dea32cc51d8163201a27aa088c48525d60b0c02e94270ada429c02d85fb007a153c1b682b50372042c492892123921b3410d86f51031042ea6486ad044a156413a81b90cae0bf406686dd20861c8c25781fd07ae05ec8cd857e80b7121401e856d0276429ca138baf00b625d449a876d0019016e29f848500ba04eca138baf25d60b0c2b690a700b6153c2fd836d056a06e401e800d056e09b4085811105fa1cec36e413b80b601742f089bb04560034085c03d04da165c06680b9858a419a02dc05d06da121401e84c50b2e003402d897504da0aac1688935284e50144df85990896100202dc56d090a017402d800d0b2e13142a785fb06da0ad40dc803d045609b42af926901722df408885e30c5204ec048901b0eea430c08583a6827708d44f88117858a3aea088c03d04da121497594270586419c4f840b98b321714a138a0e80b718cc2cc905a807b016c088805d280a112c24294270bc2172c16f856d1fd6165c01e8a9f152e25442fa813a807b1214088805d1fd6016ca02844b284e17842e5859901220b7c2b680b915962b744b0822b0aa606fc01e8aad0a9e2d943ba93a3022d02e62fb8feb0276255c4ac895d088a0fd405c893a827714fc0e28abf088a274c513411180b6509c2f09405043204440da8aa115d22b7c5628a2d0bee128c8f3819b07ea2b32088c05b284e17842e58485280a07545608adb14523f5c25185bd1fd6165c3b48ac9153a17d41fa82430ebd016e02e805b13ba075451482790b2e044202dc05b00ba165c09d89df155a28ac0d58a9e827704ec22584851fd6016c11a8157088a3bdc2558c3f03c5055e4ec8aa7144206ac54a413b890a0174108805b0ada17ec000d3130bc650bc2e3800507fa105c21c8435023a0c34153854b0772000202dc05d22124df402d89dd03aa28a40d482790223097c54e405b80ba44249be805b04a212142b685fb089606a410d8111022f2b74515896124d22b52088c11118a211141128a9512ae2af451081771c8d044611a811104f2077477b411189ee3b040ef8f3880b715b402e854f0bf60db415a94110bc20b7408881d700b60e9c4da835282230174242941105ba1784128856d0a9e17ec1b682b502b6055c11a84d309ae13649be900d0896035c08b810b022204ec1df82a6822f153c1b6838107560c441d383d7022e0c5c12c825d03aa2a7c4ef8c072829097613c833504ba2a744ee825fa842257a12ec92b24aa17442134259939228ac5148c971449094602e856d285e178c2a7836d0bf60ff42e380008433180402e418f896e1da47eb408fa0ea182202ec485137a08640da805d166e2b9450a848503aa191c13a916b179e24dc9c5405da3ce023c0da8219163e017457c818f162a0d1415d8972831f12142b6825080bb0db40da856d0bf6017424281b50432023c54e89ef08da2c9c0ea864721aa469a047c219036a15b42fd82af011e09649c190e30da61e148f3818f06da09748e281d484bb11b402e8ba0831f0974238818e84bb0abc87186d30f0a46fc3a1898284b3086412c94551591096624286472225023e10c9455141217ec2b681b5055e2774162808f13f612141a28a0504a3191c866408f86da11b4047805d8a9a0c9c806805d074d023e50685bf011d04f6084813c84370db40ff42198c8e08462428fb8840b00b4019815916ca31fa0ffcfc907a640320fccbaf00cd07262368900838b11648348753012207149dd81b904310716251855309be116439c90691fbe1d4c1af9028836b0b744dc41ab8a7a0f84265874a83373f5c2de85d10ed21d7c6998243154106462dc800c830f15142b085f108e244343c087790dfa1c1c7e88fcb21de40f430e831303f2162ca33400d801a06445458187052506464548191147e0abc0cd8a7101ea06ac2238a4f237e1de47e88ffb036a168c54641b583222c1c51f41ab833629c423881aa8337066c5468191147e003445481b514ce) (ReplayFast.packedGroup 6 0x8c01c856d219e0fc4884886910de214c225821b004a218a01cc00f00820fba012c4f909b60682011c00f0082008c86783ee8047008c007804107de284c4248033005a010c5c0884509fa056c2368fbe80471064012844b0045009620c844b08da003c019802f004a37646f084930c7a36c401c8a13001e01041f6807d285a48d2012c46d0c02003c0208025083a3edc03d83ee80fb2154199883480f7284c2fd80330062010c2b684790dd621543bb821b09f100960198f91088a00947cc4039890a48d2012c7bd08fa2162011c033005e1342008c0e910e1003e0118039002203a4007803900460044012807b0a760104021823d01020024115905f0fa101ee007803900460044020804301d5009601181ab001f00e4011801100fa00b401a8041006600c40078043047a01ec00487c304560a3c3e58313004903ae11e8009045644243ec40e98082010c11e87db04560022040c041006600b4021823d00121f0c115895b0f950096019802d1a6e34e2009c041006200b4021823d0012084c0c282c305720e2a008c02510de00cc0168259004a21bc007801100261cfc3dd808110ae171c82d882d07b611ac7d3408181ea15ea012c871001e004400980250e7e1eec04088571ffa111c416408181320aec3eb402582b2009424081da804b0564438884f0bae076c23d885708da0fd459887790e861f5a011c0390046066c0128251107900967dc80e901020092074c47f09061ec2040c041029a120c2258041029a00cc0178081090a37547b1905d1ee50096225831c804700e408d819b006600b401a81c5006600b45e18a130046219440f87bb09060b7c0ef884e804700b40198bc3010245240eb81b51426008c00783df1f1a00943ca87b90f5a0ccc19887b3172e04043da8dfd0f5603ac074817d026100960198f8d005a00d40208043025e120c16f8dfd089608ec0128c951f4106860198031005e3e6c3bb841d0341077e3f583211019046e0fe811b03f6066c1038031005e077c3e182ee840f07f408d81fb0336284c0188865232e1faa0fec2dd0f76010402182db04761f0c00441fb901a07ec16d807d0fb907ee4068a130086046c3ee84fd03f5066e0cd81fd059620320fec19b0586284c02184fd059607ee5098031005a203c119880a83370b0c0fd811b0fda0b0c0fd811b0fd6066c3f18a13040e1fa20cdc1590ada11e423f848503361f9c3f287e1187e1fb208dc11b12de0dca0fdca13006600b402181fd0422180410c84fd03f61fac3f484df006a3e6c7d683af0f3e01743f141fb8086284c10c84fd005a088c11b803503f606d2111c2c7103d08660fe87ed058e2082108c1fd042208641114211842207f4509800f0022004c02184fd04ba08dc39f825182b212143dd42379426094426f8837046e1ee212ec033005a1f8c3f78259870e0a4a128c2c3006200b46014237890a0562119c4df180508460fe821104471f7c03e881e842307f41088219858e1fb2103c04309fa081a108c043142613f40fe8041046e084410387e90faa088c0044211858e1faa103c033005a137c4d2803483fb0b0c0208031005a010c11e821283bf0104021823283af00b401a8033005e0c0c6ec41c59eda0ebc7b141b787ea107a0dac02d006a00cc0188ead075e3ac20d5c44703b5066e019802d079e122209fd2110b8209040e44039a2f2066c3238039008200c40078013005a010c09f81b50c8a284c31781ab047a01ec19482130f862ffc3e487f3196e20a20dac6450a9e00e42fc80410062003c008802d005e010c317862b26fa08f40d48213049e075c1ce82b5181a260209fc645142621940d587d70ff604fc42f419b836a00e43228033005a18ac0ea819b07be0f8441f864f105d066e0ea8a1310ce1ef423e8483090a2164428883f0eaa176c1b3882f0b62153c26d819b10c106d601c886f0c86284c3158869036e216c0e287bf00ba120c420885306ce1d542ed85b1036a20c20e2c033005a0f7c1f088410c9e20c20dbc47d0f7d06d626d924510c506be84d874f17bd056e42784df10a100e60168033079a00e43d8802d00660f3401c815b108206bc5718833036e204c0da83f508da20143b1883e836f00b416e80f3218506d68f38834807300b4019802f10da06bc0188b35086e363c0da8f8b104a00e20dac02d006612445e641af8c82056e0ab802d00660f340ad8843005a00cc1e6883f107a284c41b84df0082010c7cf87f504f23d020adc0330062010c3228a1302b60f7c0d7890510cd056e3fd815b101906be02080431f3e284c019803107be24147d484e510ba06ae2a5819b8b8a00440219396830b1f1c11587fa82c3072c006415b806600b413688ce82af186c322407d8082010c0f7822500f904f607d93068277155ca5241119d1a0ddc06a81848113463c84b81af0bca15a49f883fd008e044404490a082230ff48c785e50ad24fc484b81af008e0fa47f484ff0d16149c2e4837506f209ec00d824d2875024611a8a17001101a613a826d0019016e000803d036e044402d805d0a9e171c2b684850002024415481d506da00f4034813b133a2c5453282c5212a434c36693a7171d04ee0ea844508963cda034c069073904462cb805c8123016c9be805c80b700f424280010122075413a823500b63b12048c13b284e1784048877b0221)) (q (ReplayFast.packedGroup 6 0x28f449e855704ea13941159260836b06d44a887c1153906d61fa85f5094232bc35a8c2310f506be0b5818508ba404c20c90b3055206bc2fa83f5222e30fc38d84ad117906be4b68b1b146e06ae34c84b9163d05ae0b58b0b11a606a6242921682d70eac03d816a8343180403d810a832316e4222915282d72c2c590818508321d5406685e122d64d0c244410b82162cec0c28b2120a21c7c3c1846f23ae46fa085c16b021644140c2410b830a2c8c0858a96830b06448889035280a06140b5819b803235541ce4191952a2c5c03d8b0f08d609d479f4185830a2c5c0c7d40511a506160c294050c020e044578041113906164648471242e0b7c2428787160203343d78b14830317040c8416b82d6016c46a416b80f605ac591417d8a7a1c8c2f68425247d05ae59d816b1632501446a416b87020a44586846b0e2d01ee8f3807b02d623540be86270c5e17ec2e383ff04f651548f3856f136a093c95381cd274905f62e38615021215ea0b5c26923ce23520b3c55d27ba06e4114407b80f6479c469407ba8aa479c46391e728aa059c0b5844100f623220b5c5b922a5059e2dc844522a6231a0b0c5b924f245a20adc16102b6224a0b0c9f100ba279c4e58fd70ece3f442e889f5099218820adc9f100ba279c4e58fd7124a1dbc391805b02b627ba0a0c46d0281017602e89f302c227d449289ef045627c40ac8235139632dc4f5854b1f9a043c08480b7090600620b0c16113de27c430d8a850f1e1c8c8a889eb00ba4f6c4f9416193de05844f881670f1e51ba0b3c05d13e6171c1fe89f109be106483183b10e46156c92492ef13c648e49be89eb000e44920b0c9e500ba27cc2fc80cd07fa171ca1d405d93de14ec4f885b90c020ff40b089e908da18143c0877f0ef20ec439186f51fa251bc4fa816b13ca017423f816721420d3a0b5c46d0b72194c3d789130ec9059e2f1805d08fe42840f9416187fa27c44f785b902c2278ca1b901113ea27942e6946f0f1e1e3439186f522a2457c4f5416193e227bc8ca847107c21e043bc85831fa203342f2870913ca2a144fa85670bd9056e115853f027627920acc22b00cd054e29d82b924a1053639181a4824f049c00640e38aaa06ba03bc5bb0b9a0b24155824304f205d403b90d305aa498c0a680e30dae1d9c0b382fd040202ac2758660829b090c16482ab28ee08c209fc163196504e63268456825f08ac09d411188da16e427d40c9a22e44cc7eb407d81c61122020c04104de16f403e852880f711d4088404180fa01ec3b493711fae136402088da80f74324805887c808301f403d84a7112a0104a44925b03120cfc064812e808301ec253807d112a238402088e90ade191ca18407b857209bc03d400f801e20aa07ec00f01f904ce0078132825f003c5a1411b801e30ba080c00f18b903e6007936e81d7003c8c240e9801e1d5a072c00f080d032600780f88113003c9a64081801e427200dc00f0035011e007804680fb11c42a2824104de0ae4306407b8b7a0904a3d860880d7124c2488d5680b301646cf8c4480b32cfc6d240398bbe04fa01ac8bf0066230401a88b508fe05c201ac0331182515445b85d1088a30fc458836d0a9e4df401a88b9197a0c5c353403586da15b42fd81fe80671e9c3d4856d0be222fc01c88b508fe00d401988bb00870d040444039806a22fc2dc853b0be21e9c3d4856d0c0a1e040218033007222ec44892150bc20b0c4238878808722fc2dc853b0c0a1e0c32c877921761dfc37a87030ba20eac23c88b721fe11140e4870108aa137c276849b0bd603241b58cb500b100e645f85f10f4e1ea42b680331176485416182db115e063c44d403588da00d423c88b6806b11c423688b122de22da019c5b90a7618143bf86f50f021c8c1d884a30aa6137c385872d0b9e4eec9f2803302d615dc072835f06b21ccc33481f102a60602019c55309be074493d8576805f0b1c16289d6805b14e44b840119f6e18f47cc400f8022003c30d80388047153c03540138032122a007c00f0ffe0044009861b006600b4017881104da0b343208873004600d46fa8dcd1e5216f40e587bf0186014c41180ed05b21a443f786850ac647445f04041859a09b412082b90b824264018d1cd0f19003e0088031001e1e943d585c105720b3498787ba80630b24157803105660582018c7f1101e170412185cd2511003e0098011001e00b4017803105860b341678139253a200c3ee81cf008500c6009807b00fa004430d8641001e0104236803128ae339c1f64031805a00d4018881510121a64357861f1d420b640fb87e680fb11b423887f719ce1fca03dc01100f600343f885b922e61fea03dc0110c36170415c86090ef23f448c68821101e008c84f82d90fd9010e018802d07820872011c031005e19044424013801e004c63f80110c363f9a009c0110046186c0078041006200b402183ef0c864eac004807b042615c4879829d1046004c40f407b8f861f5c11087ea8047004430d802300733f9c63f800e80470044669801101ce0232008c0230c8a0042011c039002217ec0078041005a010c1f883ef040a0e041d5856d0c5e1214011879f04760ba43dd87ad044a0b1c68991fd1ad100e60088041001e0fc40d48da6804b3a8c1318f10804700c401680432756084a008c011142617ec00780410086) (ReplayFast.packedGroup 6 0x2b1c07d8c52823f11b445c811f0586143c3c590c90e860b8208fc00b153203cc236811503a60b84512900b057a1de405f8fd1157a12f45688101228d04565598115158e46dc82f41159566002c54c861b01f6047c08a8aa9088e123208ac471221a51d43bc8abd1fa240f416180e51171002e08a8aa9023e002a08ac8b9088e0214563400b917244343bc8fd100162acc08a8ac7252a2af425e848100862b4208fc5b915a9045600584771565002e0058186821b09e49d98fd6802f139400b40efa47a44fa050cc5f1e7d01f629d83670aae1d941ef813b29aa0ed41d98499093a069c050835100f9004e009930681c31dfc3c6916480b3049c589402580b236cc24a802481bf24fc52690b3057e28c49e58a1c81bb0c9c2a690bf24460e9a06dc36d036901ae035849681a74bd405340d18b72044494884d91f9246da05fc5d707ea2cc43bc860b0a02141c8a140bb86da3f2480683d30ad2075a058c23501c102ae16089770041029e1a184d6814b17dc2cd40a38bb22f22043c92b010d00ce01e8032813f0abc5834035807a00d204ec2cd0c3d014e289828c807f0b6c107403784c22212012c4e10049009e06d81de804b3a9c2708dd304c63c6a010c021013e047c6e780c300a6009c0128f4c804f00fc7ab80b1023e373c2088f5923a23d7c4bd8f4e804b00840868d2f009a00747ae8053023e373c061803f1eae02fc0588027071e00943378f5f006e3d6402381db01ba06543db80cf014a198a01bc03f1eae00840868d2f1eba0e3c05f80b1023e373c01380df23a20d547a783bd008e076c4c64025823e373c9808037014e033c76b8021023e373c0d6802480a70084341866d00a63d642088f4d1eba0434697804d01464c02029c053013a35f2051c1db1ebd027601f8f5726163d7a029c02100a602740f94053823e373c3438021007e3d5c05f80531dae02247b092e126ca3a22029c11f1b9e037c33e8021007e3d5c05f93511d4626bc7b0835d034e034c0f9403f9ebe3d740778d7d014602ac6fb80530176047c6e784111e9a034401f8d2f260247ec5e940d1804203bc6be844d01a24c140f940d1804203bc6be80b107560ebc24484871e9e049406840ef8176047c6e780ab1bee030c1eb80211eba3d7c091810d082234bc7a683a3009a4c5c335868d01de113485984a681770f5c62040b18042040c7af811f1b9e37dc06180bb01623d3420c8021021a34bc0268f5d1eb2047c6e78c150d0619b40ed9300817702c47a680211eba3d7c2148f4f020604346fb8d2f009a0e3c0ed81f7260102c62088f5f007e34bc7ac84190042310404f811f1b9e037c0618c150d0619b49858f5d1afa41fca5640ab8206008204fc1031bed00fe08680219ebe07c47ac84111e9a00841a580b0804307c47ac81151c723d7424a8f570176011c0ca84111e9a00847af809f023e373c06d80270cc600fc33d86d501560e04990831b1e9e0c1c97e40ab9c723d7424a8f571ebe027c08a91eb020e335c6be897d1bed02960558f4e813f02b404f8f571afa0f0c05241159c723d7408a84931eb104567af84111e9a38e47ae84951eae34bc1c7811526b235f4992866f0dce4c84058d0ab1e9d02ae08f8dcf08223d341ab8f61099e0092052cca30156029404f8ed71a5e35f48f580b107360e7c17a41f3821a34ba0bec22d045605f208fcf5f03e6047c97b81f31882047c91a41f39c7211940f941f78cde1b9c99041f183e238e20f9cf5903e3124c7ae41df8186009c05683a881bb037478841db815202747ab930b1af907661f4804683af15342e48327253e13f47e441d1894612841a881d10e8213c20e8c4a509460d4419b41ad835a02f20e6c36707ea181a0e4c3610aae14f437e87070e461ccc1cb90ef03b204ea0e2c235017a06b496941b58ae20ad20d7c55324c102d62ca80b4835716f41648279181106a616481bf055a51320d0c13b031f1d3c2fa83670a590616321809082fb31cc32f406b80d6361424a8d5882d70afc33a82dd1fed046e765862f1da5042e15f811b2259020e18684ff22b101ee0b5810b01060e040c2899907d6063c2f0940711a606847ce844502fa01ec58741a18216112a0c7c0cd031e075458b8b0b25aa18647c584d90df2455488e418f831e2a5413a8f2e831f11142258f9c830b016c085817d28aa232a0bec8d311a230fc464410b810650140b888d08107020c085940511a1042e041810b090a2342085c0831612020c58a817d0e4e420c88b810a82fb020c0ea844507b61264235810b80f62c7a041c07b01062c844ba818f162e445c38e88d30e4612141228b0a810701ec0418a37187e28d4a02889c8107020c085862702fa25ac61f896d15ee21ea0bed40510f5020e13c85bd045632dc041817d21b21d4c35c86f50bd2163c0af417d8216191c313856f09b2137c0668b5d1622501423a819a810732dc15b822b04f216f4085864707c214f4313856f03de11147eb93950ede1dc406686a50e4605f432c94a30afe127c28884d909da13bc0a381e916ba14540418b05077a0f246ba416b8c8e042e0c2816b0342485c16f9343035211f42cc810b245a1e1c066847d070206ac4cc8b0923722c7a0d5c38107c20fac03641a18342235403d9013035e05ac0c28293216614dc15488cd0ba207140da81ab12d907162dd8a1b1466)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec35281eb156240541c7855109a64bd474040ef9fee0aa404a80ef0c7e2b82077c2790b7a1adc89a40959fea1032044c5cb04f2300439a86bd062e1dcc5fb8112810317441fa82d680d7005c07a814e800b303c00290b280c738ec1ce405f817a017a014c06301dd005e0148081012a1d1413c85f9002e4ab4607806301de1dec05d92ae80c72ef41528e2e80bf08d42b781ef0bc22d7427a808900c61cc403580ef07c22ef402f8d2481df38ac5eb8f2c802f025410f82790b7a005c15b8cb7006a4f2c46680e9057e00949be8f0b08d6237a00bcc0705c2005c2e98878802f13941a680ef002e1dbc18b85570e4621fc86c857f10fa0f5c2a790c481ef173c0d7409580520254859901300120204607822b01ed025601482790102001404a80f7056e08ac65b8eb9006a0afc9e588cc81ef301c2e382790b7a0b8443c84e50ba628ec0778769062e105c8ae83f3004a17d47be40958052020400285c704f217e42a5890b255a0aa404a822b10f61e643cd88790a4a4e9c36686db0df61d4c9f08fc705fe14242888517028e03dc43e80bb1f92531443f40f7845e0f842bb839509da05f204acec31d82020e249810f1c2102062e38889117a0adc040854b12164e9c33988d08103090444482b704f2241c0b492371802243c35a85670bc240e47fd8e7b212a0afc468403f925e0022014cff5010600a40ba803f1fea02542a58080812b09e4466816905ca4b6473e8e27265605e2040c03f005205d415b8ff50b8a09e445792d9274e025201fc02902ea3fd443d4029810200fc7fb82bf25b200a201fc03f01030204485808391ae18fc4614081911e24347bc8ff511ad00fe2e682f905e609e42de918d0f1a1ae437a820109b200fc32d816304b500fe2e682f3231a1e3437a8fd508823f5c3c790630b8e3fdc09a82bf119a21ec464914d17a100a613c85cd030607da012c077040e06947fa82bf004a18bc85940258d321a0415f85f9053e184c313862b010606b411a93b9225a073c07b80d50b42006c8f981f50ef616ac19d8081056a00fc9208063005200942258035036a0a6c731403f870e0cf401f4083857e184c3158627053e1a0499580bd03564ee489681cf03b203dc08385b3042a41c49ac90a50622020400d8fdb01060c520d5c6990e5e12ac75d82cb116d06967fa8699057e3c3485e82b70e5e269c17089a9034a256203bc0770356083415882430d322b2c60092c32129083603b81ab21a632dc1628ac8835701dc5d188fb04f2508450381ab248e1b3437a8fd7171650141068ba683570b1401a407785c226a410889ad0f9e1f3403b84e5035508464d393770e5e220ca02805b132e31344c5420f83c60022103cb21146e2c6c58f8cb712d9081611a84ab001106be26f81ae83ff4e1401a8c1d153d008e1c1802308c507f6164889c826f21dc09b887a8313522492d8189276107ee2dd85bd14ed05be0b781e483ef3f4c31041178bb614aa082c1051206230c08b80a10c02010445641178142230c31f922b11ad04162aa8c4f014216e429d8ff1020a4b64a1f887a820b02842aa85b9020a12d4a1f8882820b15542dc853b01d60aa494b40a180c2246c050891d020a14ec0c081fb0c090416236847111fe2394673922b01ce023446940a180c2246c006864705720084607811718be3cec050846d092623fc719810519cd045e7d888e5001a0f8403086471f72246c2e082b924222d543bc8557217623c40fb905108f223fa030c88b045600340ff81171116003415b822b00c223941f082bf01d223fc2358ed103eb08d43bd82db0e8a00aa08bc88b001a0adc03088e5123a19141c181f500410186445854f0bf2045c0fe88bf19fa1d1411a82a7255e0db41d2806111a60b141e241fd845600342988ec4822f171c0fe888b0456442495d91f3057e234c00688bf0a62045a0fec88b045600340fe890b03ff234c45f8531017107f6445800d056e24247f78169117e14c436481f51cf507ee3bc8fd11d6a22fa0fbc8f1219e23e20fac2bf11a507ce5978bda83e3021c00441df855e16e42fb8503203a4ba20edc557288d01ee03d815a83b315bc10141b581e622f20d6c1f51e0e0bb41798eb8834f075445e8899122e10f444441a58b76174c8e94195a6fa28c20a9c5f308d60d8c45388a510ee15540d281bf27f9049e09d94e1296504964bc8a431656180c831876f26ea2a8a091c6a520c612840df82b117a21c3c87881eb0ae60e14a4f40db8a9e036a086c1d9217d00d6569800b80162b5c09288b88017048c0058ad9024e2aa42a78035157a120c23a8fcd057e066a01ac1271552153c56a800b15b21064222844b1f9a0aa41708a25045609e4760810d1e6a00d495784951e55049e56a812300162b6445c847d09062b1c61f8abc824b048c0058ad909062af401e8ab308fa2b1c1fa81531449048e0928ad70246276c45c8ad5024e2a649bb8a24824f002c3408ad8824722e40058ad915aa501ca0285e1157a112c2228122824b002c56c91791f71048e56a8ad109ee137c7da400b822a0b840058a990706008c554411580162a645128ad7022a4cc2005c61b144a002c56b82bf05c20adc08fc645004104563bc8fd1022a2acca3285cd15a904567e8906d157a22e44f682c915320b3c4ed810118c6133409694d88017002c54c8115023e) (ReplayFast.packedGroup 6 0x1e2c800886b05c21bc41fa80768093186c09b8ff507ea002c5948049153d04de0098024826b4c0c13d412591f2002c4514115881e4aec1534107809e0b8207cc00b133d03be519800b1615033651a800b162d004e00980f50af6033432240e99486002c59e40db973e002c53540cda3ce004a05ec1dd00162eba00bca5500162dca009c0170026033407488a10f461e8443b889d114e06fc15685f70aae0f7c11594470a7e1d443ad90010d42514c36f9181050e4e741b0836506d20c0412582490c92316a00bc0bd0192005c44e82c51135034e0058a9e817b0afc13492ad002603a406680bd1142229423a88a3114e313400640cd8016032603081d48027515423b80128047002c0ea40138046004a056c6450011008e23b80e9004602b405ec1fd115902b600580ac804702f47fb82a901ce4044074800b0046267c4e289750bae459c8954023801611dc48e800b202211dc07488d30016008c0ea40bd801a11dc07480bd026e253a05ec00d01ce11dc07488ad231a1e2c8009181113900be017815b05962a4a05cce6b05e23cfa056c19d123901c615f80ad009e08ac91981ff045648cc0064051845648cc29f8555037e01c4071838323f2494c935938100a213a417e8281060102b615f82cd0592286c00581fe809f02b4115853f0aaa00d49c28eb50bb20b343c7878d0f162f8c35287230d824324a23835b07c602e415d930f009e1b8c7fc8be90b1206f41c6827304e209ac05e40ad806a02e4037c53f045617641668be30aaa3ad43c78723288e0d6c3c986df0f1a1b04352938505764c3c0278ff917d20c042c481c1037a09cc13880ad04d6197c336869500de05ba05cc035270a29ec054c0a90c3602e4156811e817308ac2aa861b006a4e1475a878f0e4628e4a518617149502a62aa82a9015200d49c2947914f60afc51c40a981720aa401a804f845614fc2aa85f316f62fa475a85d9059a09cc3c7878d22b61a9439186c10b0a16247fc939d288e09ac054872b009e406490d40bd8cbe340c0f240b981720aa408a91bd270a003205cc1bb037e06e42aa82bf02b602e4a23874f1fa2338c01a40b98bf20f7c1f08b0501b62bd2053c035010709b405c406b80b600a40ea40638bc245ac0ea9407046a2ebc05b405fa80a08d45d78efa806319147de400b8062005c3408279001600c400b805f12e6018c241940502b608d41108ec480c700c400b805b0016017c5848b151fae1dbc3b4876720c6420c379806323ce2c7a031d1e5222e31d41958af9019a14542b385e109b2135c53a904480bf00c400b805b04f2002c2de805f12d2018c17085c500d613cc4b5913d1fae03343b785670bc217b40448966810329d4053406b890650140ad8235044a3b12031c031002e016c005805f12d20f7c2ab827909ca45446268c570ea625ac18b86f500e61104031405f8062005c02d8279001616f415b822b0a7e32dc07b80cd00d6017c5888b051fae497c09d405f802e00c40058279056e16f4115853f01ee033403585e10ace2d7402f84f501f101ae2f08567045650149b3815b05861cda02fc031001616f411582790a7e03dc06685670bc22d7426c801700b6112c02f8b01088a03bc79a405f8b7a08ac13c853f0aae4e6c93085d1152900a600280c8801701ac0df8031002e09e4a1080d3001650149b382c32392462c366822b0c762772005c5c7002e00c403582792842034c2f0856700b606fc2fb800b088211148f3805f280e020410f92af249a391c01481c5017a148c9d48abc8103005c01885f700d606fc02d82792842002c22291e700be0b7c15880810456020c0c68493185630e416281068107051461582c51581020676180831d71017e11a8a05010e280c4fe853f18da155c9de813a8017112c00b803100d609e4a1082430bee16f464491e7001608d476084ab01021c62005c031002e01ac13c91e71912034c2f0856705be3c641628107045632dc0058ec116ba13d402f4107848617dc2de8ac901022b02077cec1177a4abc79540d381a609e403582b1048616f4077822b0a7e4f2c07b8abf0d6e3f5a077c0d301de173c2e88b9281df034c018801700d6016c0df85f701de3f5c1008b9316e2136426e91e7094615745c78b8d223a3f2418b81e1128e11ac37f40ef84f201ac15882430b7a1ada069c27900d6508400b8031280a517c241805b019211040028a11140228242e7923700ae28340eb89fa8193018c81f845e8113403419180d280d700c403585d30ba250749bb895e80d701ac13c85bd268901ae1558279048616f403586b71fa901ae13c8031002e16f4222806b01121af43b9820127ca136427282e10cb64bd49e7899b280a24c2044c2ab04f2090c2de825680d72674a028932806316f404485cd04f200c412182ab0592498c35a8256806301ac7fa808904f216f43ae8951163a060c018406b9fea022413c806b0b7a03bc0648107152e2a4c54c83670ac22a141f2878f09b21bf47e4911d15220c5c235854922f5032607780890192041e1208b1d0f1a1ae40af40c984f201ac00b85f9152e2a6405d8a9108d6032479e8481152903be0448cb7153a0adc2f78c22812b0c5c98d866681134f6c7fa87d31fea02240928b3881133fd45b080ef0c7e02542508ff705523f9c035802504f2022489c81690a86300439a81bf09b2)) (q (ReplayFast.packedGroup 6 0xc00b937d22120afc087804902e2018c03540198006005c241805e800b001c00180170b8e0014018914b12820c5c1ef8557003200341938c5705c100660038003002e00c44a0855707be004c4a285c7000a452c18b893f07d611ac7d1800d0906006462b810904ed000e00380031286000c00380f8802f007400b8007004600a43a489608053001c00b801d0046003415582430592000c3c6878b0d721b04800912b239214444b0806916c615d448a813104a6095c34485c301e1008e00581cb127500760038ff512ea002c49e4017800e253c00589c4800f000c016801701b63fdc00e822b000e1914056810f22121dec18e401d803a008c297800c802f000c00b8029007600ac2a7937d057e012c024822b02e2043c0a880b680570ff42e3802b00a2012c002914b021e040c9568fcd061a146ca0480b3003101462f185c712160afc7bf815d000a075400588a6805700ac23f805b0062012c973851d046a02f4762402b8bc6171c009802b12160afc7bf815d088200140ea88bd0a3a002c2e98a4d14b6015c537402b87d626640258005054e120c00c92bb021200aa025c1d5001628f2024c0130bf2120c00c862b00c900ee00b80030052171c00990b50076120c0cd4029819a05ac0924017800600a409281bf00b6005c0258005045614fc028804900a612840d08013026e2982029ca6300162e42028c04b0a7e016c00b8557037e17dc0f083eb06c209141ee87511fbe05dc642404b83aa002c53240298506004c014819b0052012c0058171114d00a6025800b280a02f49268a29280a08d4241805b0bc60ff4002802908724d9c08e84728097178c1fe81d5000a0324241806b08724d9c08e8062806311fc02d8170805b00b40018030808b012c04a40318c363fd4009864503aa4424809800b01be29945378a3d08d606a40a980310902296a016c00321ba15540098045005a28dc51a822b00a20d8ca51846b0299014686e85c714620654003914b064e01c2016c02d055a0b2402880a8805b06fc2aa82ad2136038c34f84d9005901162aa82b7008a06fc84d82c901c64e0434f84d9005a013a022d0dd270a034a016c13f0cb5009611a81f0803b3fd40744003808a000c012801d27b600b488b871d001627140ea8bcb056e08ac057402d8006011400e800b1fce2db200ec025008a002c0ea801d00b2002c0ea8061180e014c01683df01de2de403d8990805b002c0ea8c0707ea17d403982e113220d9c2ab80810e0a1d4c1d9802d29660cac8fb89ba81031b3c4b04073801607541158073014e2ca2039c00b03aa08ac60384a100e60fd42fa8b0b03b61d4c3678a9e80f712841158073837e391c0d0809680a7002c0ea82bf26fa26140f18b5b168a0fac15b81691d9e3fbc743401d808a002c0ea802500c2301c1fa911708d60f840b9871d0dee051c0a48723003a0324a06805b00a605ac03d4053980e0f84391940d0e0e11ac1b185f5055601cc0e4855700ee014a039cb7902462642030c00b03aa10642e2890b00c2445c1b1846b0a7a0f8438e90b10dfa1a9439185590aae03241c9807b00b60c5c15581e713210186485800b03aa112c0308049130a078c57d808315590186005805980b60182024c327201a03740eb811305110116006804500060124222802500b2445c38d87210dea1b4c03982bf129228f484a8a2880e74ab40fd91b1145101665268049888a009420c8c3f03c6294c06f844b00920b0c3178ef7046a1dec16f87450229012644f893f0a7e016c33a8b2d07d6291451881db198a06fc0c74045808a075c80985f9017619142f085670b8a0c8c20c8080808b000c012804514fa003453b844501861d4c38186f523ca0cac8a78059009201ca061c2e10456301c09d8a5900b62292024c069006901162a78381004a011400685d1088a31246268cbd0ede1d9c18b87230de647941a5830900920cdc377869b264101262dd802d272a0f5c8628940808b00340018025008a3fd42978a42808b2524022805b114d01162a183f5094211142dd854f0bea296c1b38f6914fe159c022877d139e28a4a0c810b1479011622285d10e221dbc496841e804b004c02280250a9e04dc5368945001a29bc11585d1088a312462684e5197a1dbc52b83170e46169c8624025808a004c0128048815f1a9439190f10a22528a024c045002629b44a28a49001a29bc1158c4909ca1dbc39190d8808b011402480af002626a40ea822b01062b2a057c00d0093002c0228013128a29bc9e58a22808b0124485800b002628da001c04500050126009890b164101162a581570525000e024800d088a000c59281068007012400684450bae4374057919901860fd400190490e3e0112061c4450bae02bc8cc8013144502be2c485bb05c228e416481bf0c42400c9b640038832118c02490dd001a53240018713008b030c826400387ea11142eb91e50842108c0618621209a1e3c3c687930cb2418c35286f50dbe43fc2f586a3008a09f4062849f015e000a062d0170c41030e1648a1a80070d443db8003019e1a1c3328c1b0f8a12ec3fc40038006030c14c83e6808b09fc13e83510be605241d082f105f618843c681270d0e033c02280c5052a07443b041278cca306c00e81e50f8901de1ef83b50766049c99440498bae17cc00980490556090c16494430c42) (ReplayFast.packedGroup 6 0x21c049413f8ace00d209bcacb1dc6338c84f8bab0ac2282c0808b7682670b2c1668938825f1e143c99004822f1c843c2814081a3000c0748ea8818f03a4012844503f101de44585b901d622249ea877f0dea04bc43e80771102045c44780c70bf60344624887f05c215b410d412f80ee220408b888f018e01f6075834480ef04cc444812f022e223c063879b0f3203ac236860b0f021dfc3bc87830f0a1c1c39186f52176196436f813710fe0d9c928855707be04ec03e84570b0e1634a06822f0d4601da09bc1170206223a097c12f026714ec444412f8586045c44780c7262621fc23680eb0c16494443b877f0d72161c0988016822f03ac097887d0a8a045c441908908de21fc30581330ef2221c7e88535213104be097887f026e075c099c133231e13644448817111504de07582e121ce1de47e88b1d002d04be30d80eb025e02644414133822e220c44080eb08da02fa097c88f022f005c29a8877056621ec2e085d9245621f42a284712359031e08b812f026e005c06380eb10f604cc201911910fa11c48df87791ff61c949f04133818e21ec0998016826f031c005862b0c5e00d2099c8810836222a063c87701f6031c00b88750c5a2222097d1e7022f220c07482050016000c9a1410981d20082075c2b9057621dc15c91cf057603ac4a2846d001a0aa49fb8921002e09d4165810905ba3c6a084c01d1e7d03ae8e782a901d502be13a841b015d038600180e919010366805800c81ab1de47e8872301aa463c02d810109b226ac4ef8eb51431035606a85550aae03e45c340d58ef23f4439180f9003a03547e8853f025e089c5c340d58a7e035409d94b3043e13640fc80d9167a3ad454f40d98ad60b64101808b031103565c38ce31571031e16d8022815f47842e985b9055e0b1412394b90d62077c35f86d91db2099c17f82fd018e30540a4849303321a2404786b2810f420c8648140806f23c406d88b311d6106c463403581d218d4001800a8063021c07784ab068a12a2001c003002e00d40188445016e151c2f182bb006e00f462c40378062111405b85e315721ba4565839118b100d600b80310bc2172c01b839100b600d405b80e301c202f402f8c7523b23f5201ac0351596288c5bf8d7e806f178406788bf117616e49ca88bc806b151c236803715722ad41ea910509b213745528fc9006900de1fa8117208e16e456e4003806e0b6c3148133015e3ee40014037815e00dc074910e806f04cc06a80d90bc200dc0c98109053d00de074803681b302bc06c4133815e037e16e80f301b303a431b40cd81d207e2057c5e301ae02bc31386310bc200dc06681930212074a066c5a902124702057c6270c6217842f185a9225a0a7c15080d9032600da029c2410b4900c62f1813300a6178c09980cd0b7a037c2f080af00624f6405641338bc600942f185a9225a470415486e101f603cc09b8133116904de304859d08da265a099c6e10efe1ae409888a2804b03a401240199522006457d403b88da2faa00cc03b12ce006457f82bb237a2be200cc8c50032479c579411188da0fd47e7871b0e0604448f28c751225006601d8afb0b722be402d8aef003216bc0f04019807616e4a02801902b501ae53989ad02661dfc35c806b057217040988ace8267402c035413184824fca093c9d5059e2ac2033c0ef00cd049603882470155012e032804b015a029c3aa80628007000c0d34123800607ca020c0030081047600181848233000c08c4115800610fa089c00312ed042e0018208820f000c18f41038006458a07cc00324c903c6001939881df000c49b40e98006191a071c00315bd03860018acc81bf000c56240dd80062c3206dc00311e5034e0018a5e819f000c46040cd80062e72064c003148103160018a868187000c48f40bd80062aea05dc00315d902de0018ae88167000c5ee40b18006245a057c003172902b60018b988157000c57240a980062f12053c003170502560018a148113000c5c4408180062dba03dc00317b501ce00189c680e3000c59b406b80062ee2032c0031761018e0018bce80c3000c160405f800628b202cc003151d015e00188aa80a7000c534405180062532025c00316cd01260018aae808b000c528403b80062bf2019c003130d00c600189a0805b000c4c9402b80062232014c0031381008e0e9813306f60df400d401d8006190a00bc01710f200744ab802328be2562011c879000625944b1846d003a255c1fe89610b72173407086f50046255482f9089236e457c4a940238006258c240804312ba12f43c590412192254c8b881d705c10076001896512c6008c43c801d12c9008e4ac846d17b2258200bc00312c6257c0198016803b03d400e945712a9007600189630ac244043c787910dfa1c1c32c83ff088e254c23881870a8a4cfc93890ef1f9616dc1978044802f255443c800312c6005c238846d12a6111c4ac40178006258c49d85c10a7618143c087230276089400b82b9283a27343748958803311b409487810e461c1c29d83df208e1dac2c88cb8802f000c491855912c6005c11286431276170415c8b5507be00cc4aa401792be062c491401380d22b0a005c0030155001e2e48088800b000c32180b08007000c00381d500162522001c0070026001400580031352261423580191115000e2a780050016))) (q (q (ReplayFast.packedGroup 6 0x5411a8107018500561b8933301c203a40a38015230500d649780c2804704240a280f301d2470a00ac007019a00940018067001214ec2dc892925220ffc102401181d603c2001c0030215001e0038011002a028c02d804b004600dc0218035153a16b455b4035800e004400a805b008600dc051804b004600d458480eb1a36438a01ac0070022005402180370146012c01180eb0b5a207440d80348087120c06f40378906501402580231266277407581170da6425406f805c806b008c025836708da494430583fb07f21e043bc94cb2176070c0e38138802b001c00881d5006a0054544802315ce09bc02989c2802b008c1fe804b006e00542368140802b1dfc3bc86f51fa2519401185b9025612f4280850d00862adc4738441002900de01b87791fa204ac25e89b10a1a010e2408042806f012c0118759232a01c201ac1d50b9a4694573402981d6047a00ac04b004611b482f86050ef23f4425e850d24ea2c7455b40118046012c236800700c600441618093123222f400a8103006d0056011801511a202bc0ea4015800e008c025846d00c60044161809312320b6c44c8cd900ed0046011804b010e1e2c08b86c50022005404c8919117a00d409f856f121e22640bf85dd0596424c4534011a62600a448c4007802223dc05188bd0046012c23683f50be203ac1a2860b11c61dfc00389070d9e229a008c02300f20194141804b089a016c23680eb022e1af4051860b0f021de437e90bb002201ec426884b16e22b044ce804714ca0904136858707f60fe475b8255171e0594003864d03c201347e5407b804603ac02586e9156e263c52d824104da169203cc06503aa016c03c807b088a012c01191050ba20fd42dc846d01d607343038087107620e428387270ed2179c14b407b804602bc56040798096008c58a811116110196025802308da01945cd8093059a2b02032c04b004601f4025802308da01942df807901d602fa03ccb69000e2f1a032c01d00961134011846d1fda2da40038fbd090e019459c811d1f8a0b640d88e8e80cb008c0258fed01d618243bf801d19be0fd40528ae6809701ec02583ff23060194025807b088e2342032c02303aa02bc03c404b809601eca2a80648097012c048819e8097012c03d8091012a01ec070806581220754025806511c50246048802300f60ffc0ea80a7013a02ac0c892e3015102ae0ea815500f102a60ea8079170a072c58440a7a3ce01ea048c07b0722007401181d50b72012c03c8119018e466404840a3804646840118007236d01ee0258b8d03aa008c2dc807900c6048403d409d83aa012c03c8b1503962e6a04ac0fb05d5012e02588fd0096029c4d380a914de012c0538bb3012a01e401185c1013a028c10f84cd16e902a6025801d0409029e04a804b00f25014a178a090ace29bc5d489a709561b0a04ac02301d6012c04a807b0ef23fec0a1940511f90256105804b80f2012c23a813d009603a4a2e404ba8be067c00e802328be03ec8078ce707d607548d2827500963ccc79f849102c101e603c8ac880f7008c87391a31742001c5a94079917a479c0118477088e007455b83eb1ffa2aaa038ca4d000e29da032c02311ee064401b406381d6008a025c077004500a658e88bc8023115c22a836716e1001e003836d201a3f240d9810c800f00a4893900d1f9206cc19385c907020c8c1a184fd098a001c243801d1f323e1c19c80d708960042003c5e10ace001a023c02316e249445c64029805217fc1fe8fc9201a172486d84c3235500a61fe85c9201a3f2419381b321b6011c2f280790a3e04d2011c0b1009601c401182ad0051008e0628065009601c40558023280a025413682d101f2018a032c07b009601c405586e50051012e05880230156012c241807b003a0b3403282d9018a09b479040658046012c24180048097008c055804b003a0b74a028095046a03bc363404b804602ac0a5807b059a3ddc16c8004804702ac06d804b0162008c03d800301d24d0a011c61b000a012c05882d9015a008c30d85df003a0b343108f770f1a121c3608c6302f6424c0624023809602c407f80230c360012025c04b02460752025c0b1015a118407491e700961e1c16f8066809702c402d80a700ca0d9c05683f500e217dc09285df00c6012c25183210666141404a81b709b215bc16f87110e1a3f240b3875f096602a20a3c0031d51051630d80eb0119050607591c48267025c075809880ab013402a81e8823303cc011c2d9004504160998016818703a4004408d811a030a059c0b3020a2edc236801d15d63cfa082c0b3003a2714006900b0f0202cc07d922b00464c445b6835f06ee11c45c3891d19be0edc11c40e781d60082046c08d01b703a4033408d81a20216074800a806f036c04288ef002a23ac01b88f5011a123c32a916f08e2236201bc0e7114100564778085006e036c0a0810508ea45bc08c88d9002a225c2388622820b036c4778141089a04120a0c8a1011a039e477803701b622cc31680d1112d0236477808501b623b423681290ef23f4447a8eb51165021606d85b911e100de01b88c7010a0b144594085810a23d446388a101b603ac2e0824311e209e404688ed022e1af412b408d81b611d48b7930711b2039c2389008810b231c06d808511da02340738ce711b246a4459409381d6) (ReplayFast.packedGroup 5 0x24ac09d401b846a00bc494811a8033003c030811308da004408f84831eb5003e23680268013003c004801d0101003e003801d0c8a00740758009004200344c44009800e186c3228009002200ac00782170a76155400c93f705523e3c94b85d91559002611a8008801f004401580230586006407580f303a6186c01880330c8a003c014821f00361364060800d0229006e07981d31f864e340e78ccb032e146c290801b1bae022ca6b87308067008c258802b0c36049c03781048063172407981d301fa10ac15140298c3619141074009a4ce0022011c4b10056008c2e0893f00de2872011c02300550066015861b0052119c00c82a900560b241b7812f0f161b4c04f402b800e012401993850089009e0018645000a047446e81f8804b0404096402381d626ca00fc0e901cd003601582c304560024005800302b20aa4141800d1926324400880f3271a37d40e9823f0b5201fc7428025059a02cc00f8059001e01ac2de8c9119260aa409886b5021e32bc22780b8803f174c00f800d045614fc011818103da1e043bf87850d4a1ae437a87610dbe17a4065830509b2068c2768cb500aa03b4347813110022a0c32f856b09a6026c99b402584560024006800b02b20aa4015801101e64e3403f8e85047e000c0188011001a0b0c01380b700be12e4012804e804f155400f800b01e600341158df500460604946931f0f0a0d6c0d186df060a009c6e680d701ca1de47e887810a7e00d406a81370baa00ea01ac5551f1d00c651785a5017500ae0ac801100160b640068f20804b4e1411580090016056429f8555002203cc9c685a10b5201fc00680b70b7a173493080f709b2038c25f84c10ad6148419284d300364cdc03a8dd6803b000c0424011800e00440428003003a22b42e080eb24221dfc35c88c323e2058c37a891d26ea24348068040803b0044075853b0aaa3e3c050401385060212008c0cf011a00ac003938500ad003600e80f10302317c8f3869908da000c008800d0c121de485d8ffb004a004c047803d012e02d47e7402581e2007462f91e70d3211b40c080110c121de485d940500b605dca6a8096801b0094a01800c803b317c57580310d3203c40c0801d08da4a540bb8fbd090204ca018c0f10302111c23b945f012e05dc880878b219244340348a1d04f22ab2012c0691775008e6bf80d8802b000c0028003000e03ac00a8939020a19440664015800e000c00e81588007000c00a401b849a006a00ac0d1006a0e4400a80d105ba008c15480430062030a00ac0d101d20054003823500ce07e406185b902521dfc3c186f50cb21b2c012814b007d005600380e9028e)) (q (ReplayFast.packedGroup 3 0x6632282d927ee043c00c400f81924fdc0068050800b07bc002800981d606049ea87791fa21dfc35c87810e46002400f853b027608ac00b8eb50262253a004c01f001203ac0078645023e006c2e0800d1289006e004801f001e01ac07593d50ef23f4475a801f01d6047c322800d002d003e00780eb0a7611b430587791fa2007c08f86450036536400680171d6a253c4ca8039099a318c01289a2802b00540ad401f8006006e030801e80333084957806c8013111c00c83e1001100668f38645088e03d400c931108623e9a00cc4710011003e236800f02261b8c3c0872300c2047c005853b00320044000801b0dd2) (ReplayFast.packedGroup 2 0x70022002400080030026007400580050029002e1ef801d0c8a002c000801880070034044802d0012000400180dd01a608ac04180bc801b002400080d3003602f2000c0010012191403380010c8a0004004800b05064fdc266800f0552003410f807302da005a00dd3850059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28051 : (runProg 6 (evenMask 217) (s28051,get4 s28051 0) p28051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u92 := (R (R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96) u124 124)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s28051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4311 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,(R Z5264 u120 120),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6042,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3158,(R Z7397 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4912 u15 15) u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1418,(R (R Z5409 u90 90) u124 124),Z1418,Z1418⟩,⟨Z2445,(R Z6492 u64 64),Z2445,Z2445⟩,⟨Z3422,(R (R Z7518 u92 92) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u73 73),(R Z5034 u15 15),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5533,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3680,(R Z7685 u47 47),Z3680,Z3680⟩⟩,⟨⟨Z938,(R Z5132 u86 86),Z938,Z938⟩,⟨Z1924,(R (R Z5747 u120 120) u124 124),Z1924,Z1924⟩,⟨(R Z2885 u64 64),(R Z7015 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3877,(R Z7807 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4412 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z5318 u90 90) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2212 u47 47),Z6210,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7432,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4941 u15 15) u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1496,(R Z5429 u91 91),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6562,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3528,(R (R Z7587 u64 64) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z739,(R (R Z5057 u86 86) u90 90),Z739,Z739⟩,⟨(R u106 Z1743 106),(R Z5563 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),(R Z6830 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R (R Z7704 u64 64) u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z984 4),(R Z5163 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u110 110),(R Z5824 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2934 121),Z7190,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4057 u15 15) u90 90),(R Z7836 u64 64),(R (R Z4057 u15 15) u90 90),(R (R Z4057 u15 15) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4548,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),(R Z5338 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6322,Z2242,Z2242⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7457 u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4964 u15 15) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5477 u91 91) u120 120),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2610,(R Z6642 u47 47),Z2610,Z2610⟩,⟨Z3575,(R Z7638 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z756,(R (R Z5077 u86 86) u90 90),Z756,Z756⟩,⟨Z1808,Z5655,Z1808,Z1808⟩,⟨(R u53 Z2758 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3793,(R (R Z7730 u47 47) u92 92),Z3793,Z3793⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z5188 u86 86) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2011,Z5856,Z2011,Z2011⟩,⟨(R u57 Z2953 57),(R Z7234 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4120 u15 15),(R (R Z7852 u47 47) u64 64),(R Z4120 u15 15),(R Z4120 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4684 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1347,(R Z5382 u90 90),Z1347,Z1347⟩,⟨(R Z2342 u110 110),(R Z6398 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3352,(R Z7480 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z563 4),(R Z4997 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5502 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2672,(R Z6702 u47 47),Z2672,Z2672⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R (R Z5099 u86 86) u91 91) u124 124),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5699 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R Z6958 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R Z7768 u64 64),Z3837,Z3837⟩⟩,⟨⟨Z1090,(R Z5221 u91 91),Z1090,Z1090⟩,⟨(R u48 Z2044 48),Z5962,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z3036 121),(R Z7286 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4340 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1160,(R Z5288 u120 120),Z1160,Z1160⟩,⟨(R u106 Z2164 106),(R Z6058 u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3181 u64 64),Z7409,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z316,(R (R (R Z4917 u15 15) u86 86) u120 120),Z316,Z316⟩,⟨Z1470,(R (R Z5414 u90 90) u120 120),Z1470,Z1470⟩,⟨(R Z2449 u112 112),(R Z6513 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3428,(R Z7530 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5044 u15 15) u124 124),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u1 Z1663 1),(R Z5538 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z6794,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R Z7691 u92 92),Z3691,Z3691⟩⟩,⟨⟨Z956,(R Z5137 u86 86),Z956,Z956⟩,⟨Z1935,Z5752,Z1935,Z1935⟩,⟨(R u57 Z2918 57),Z7025,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3881,(R Z7817 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4492,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1196 32),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨Z3244,(R Z7436 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4949 u15 15) u90 90) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1500,(R Z5448 u91 91),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6581,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3538,(R Z7602 u47 47),Z3538,Z3538⟩⟩,⟨⟨Z744,(R Z5062 u86 86),Z744,Z744⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5574 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u117 Z2744 117),(R Z6837 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3760,(R (R Z7717 u64 64) u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5169 u86 86) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),(R Z5828 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),Z7196,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4063 u15 15) u91 91),(R Z7840 u47 47),(R (R Z4063 u15 15) u91 91),(R (R Z4063 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨Z175,Z4604,Z175,Z175⟩,⟨(R u57 Z1253 57),(R Z5355 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u42 42),(R Z6338 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,Z7461,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z404 1),(R Z4970 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1557 32),(R (R Z5484 u91 91) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2634,(R Z6658 u110 110),Z2634,Z2634⟩,⟨Z3589,(R (R Z7642 u64 64) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1816 u100 100),(R Z5676 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u53 Z2763 53),Z6905,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3806,(R Z7740 u64 64),Z3806,Z3806⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5193 u90 90) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2021,(R Z5860 u124 124),Z2021,Z2021⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7244 u92 92) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4144 u86 86)⟩⟩,⟨⟨⟨Z225,Z4704,Z225,Z225⟩,⟨Z1364,(R Z5388 u90 90),Z1364,Z1364⟩,⟨Z2347,(R Z6434 u110 110),Z2347,Z2347⟩,⟨Z3359,(R Z7484 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z5001 u15 15),Z618,Z618⟩,⟨(R u32 Z1607 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2679,(R Z6710 u64 64),Z2679,Z2679⟩,⟨Z3639,(R Z7672 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z882,(R Z5104 u86 86),Z882,Z882⟩,⟨(R u53 Z1887 53),(R Z5704 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2844 117),Z6973,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3859,(R Z7784 u47 47),Z3859,Z3859⟩⟩,⟨⟨Z1100,Z5227,Z1100,Z1100⟩,⟨Z2060,Z5978,Z2060,Z2060⟩,⟨(R Z3074 u64 64),Z7301,(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4364 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R Z5303 u120 120),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6082,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R Z3205 u110 110),(R Z7423 u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z327,(R (R Z4922 u15 15) u91 91),Z327,Z327⟩,⟨Z1474,(R Z5419 u91 91),Z1474,Z1474⟩,⟨(R u48 Z2465 48),(R (R Z6529 u64 64) u92 92),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3445,(R Z7567 u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5048 u15 15) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1698 65),Z5553,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),Z6819,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3721,(R (R Z7696 u64 64) u92 92),Z3721,Z3721⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5145 u86 86) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1944,(R Z5804 u124 124),Z1944,Z1944⟩,⟨(R u57 Z2926 57),(R Z7030 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3885,(R Z7826 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4508,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1205,(R Z5328 u90 90),Z1205,Z1205⟩,⟨Z2224,(R Z6278 u110 110),Z2224,Z2224⟩,⟨Z3256,(R Z7442 u92 92),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4954 u15 15) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1505,(R Z5453 u91 91),Z1505,Z1505⟩,⟨Z2560,Z6606,Z2560,Z2560⟩,⟨Z3548,(R Z7622 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z748,(R Z5068 u86 86),Z748,Z748⟩,⟨Z1777,Z5579,Z1777,Z1777⟩,⟨(R u117 Z2749 117),(R Z6852 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3776,(R Z7721 u92 92),Z3776,Z3776⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5179 u86 86) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,(R Z5833 u120 120),Z1990,Z1990⟩,⟨(R u121 Z2943 121),(R Z7201 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4080 u15 15),(R Z7844 u110 110),(R Z4080 u15 15),(R Z4080 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4612 u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1299,(R Z5361 u90 90),Z1299,Z1299⟩,⟨Z2304,Z6350,Z2304,Z2304⟩,⟨Z3327,(R Z7467 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4975 u15 15) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1564,(R Z5494 u91 91),Z1564,Z1564⟩,⟨Z2660,(R Z6670 u64 64),Z2660,Z2660⟩,⟨Z3595,(R Z7648 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5088 u86 86) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5682,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z6934,Z2806,Z2806⟩,⟨Z3827,(R Z7755 u110 110),Z3827,Z3827⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5205 u90 90) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2027,(R Z5865 u120 120),Z2027,Z2027⟩,⟨(R u57 Z3002 57),Z7259,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4720 u120 120),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1399 32),(R (R Z5394 u90 90) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u48 Z2362 48),Z6454,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,(R Z7488 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z5009 u15 15) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1612 32),Z5523,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2689,(R Z6730 u64 64),Z2689,Z2689⟩,⟨Z3645,Z7676,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z5110 u86 86),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u117 Z1905 117),(R Z5721 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),Z6980,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3863,(R Z7788 u47 47),Z3863,Z3863⟩⟩,⟨⟨Z1130,(R Z5232 u124 124),Z1130,Z1130⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5998,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7347 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4403,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1179,(R Z5311 u124 124),Z1179,Z1179⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨(R Z3209 u110 110),Z7428,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z332,(R (R Z4933 u15 15) u120 120),Z332,Z332⟩,⟨Z1479,(R Z5425 u91 91),Z1479,Z1479⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6542,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3495,(R Z7579 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z735,(R (R Z5053 u15 15) u120 120),Z735,Z735⟩,⟨Z1713,Z5557,Z1713,Z1713⟩,⟨(R u53 Z2736 53),Z6824,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,(R Z7700 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z976 4),(R Z5159 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z5812 u120 120),Z1951,Z1951⟩,⟨(R u121 Z2930 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4049 u15 15) u86 86),(R (R Z7831 u47 47) u64 64),(R (R Z4049 u15 15) u86 86),(R (R Z4049 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4537 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5334 u90 90),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2238,(R Z6305 u92 92),Z2238,Z2238⟩,⟨Z3261,(R Z7452 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4960 u15 15) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1513 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,(R Z6626 u64 64),Z2582,Z2582⟩,⟨Z3566,(R Z7633 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z752,(R Z5072 u86 86),Z752,Z752⟩,⟨Z1789,(R Z5583 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z6873 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3786,(R Z7725 u92 92),Z3786,Z3786⟩⟩,⟨⟨Z1023,(R (R Z5183 u86 86) u120 120),Z1023,Z1023⟩,⟨Z2004,Z5837,Z2004,Z2004⟩,⟨(R u57 Z2947 57),(R Z7227 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4104 u15 15),(R Z7848 u64 64),(R Z4104 u15 15),(R Z4104 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4640 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1313 u10 10),(R Z5367 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2320,Z6374,Z2320,Z2320⟩,⟨Z3337,(R Z7475 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4991 u15 15),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1593,(R Z5498 u91 91),Z1593,Z1593⟩,⟨Z2666,Z6682,Z2666,Z2666⟩,⟨Z3615,(R Z7656 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5094 u86 86) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R Z5694 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z6941,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3831,(R Z7762 u64 64),Z3831,Z3831⟩⟩,⟨⟨Z1079,(R Z5213 u91 91),Z1079,Z1079⟩,⟨Z2031,(R (R Z5870 u120 120) u124 124),Z2031,Z2031⟩,⟨(R u57 Z3012 57),(R Z7277 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1407 32),(R (R Z5405 u90 90) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2441,(R Z6478 u110 110),Z2441,Z2441⟩,⟨Z3384,(R Z7511 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5026 u15 15) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1620 32),(R Z5528 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6779,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3672,(R Z7681 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z5114 u86 86),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u117 Z1913 117),(R Z5740 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),(R (R Z6989 u47 47) u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3873,(R Z7796 u64 64),Z3873,Z3873⟩⟩,⟨⟨Z1143,Z5249,Z1143,Z1143⟩,⟨(R u57 Z2100 57),(R Z6014 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7385 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4289 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4316 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,Z5277,Z1155,Z1155⟩,⟨(R u121 Z2121 121),Z6046,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3175,(R Z7400 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z304,(R (R Z4913 u15 15) u86 86),Z304,Z304⟩,⟨Z1447,(R Z5411 u90 90),Z1447,Z1447⟩,⟨Z2446,(R Z6494 u92 92),Z2446,Z2446⟩,⟨Z3424,(R Z7520 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5035 u15 15),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5534,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z6789 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3682,(R (R Z7686 u47 47) u64 64),Z3682,Z3682⟩⟩,⟨⟨Z941,(R (R Z5134 u86 86) u120 120),Z941,Z941⟩,⟨Z1928,(R Z5748 u120 120),Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z7021 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3878,(R Z7813 u110 110),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,Z4416,Z88,Z88⟩,⟨Z1186,(R (R Z5319 u90 90) u91 91),Z1186,Z1186⟩,⟨Z2213,Z6214,Z2213,Z2213⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7433 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4943 u15 15) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1497,(R Z5430 u91 91),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6568 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,(R Z7596 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z740,(R (R Z5058 u86 86) u91 91),Z740,Z740⟩,⟨Z1744,Z5564,Z1744,Z1744⟩,⟨(R u117 Z2741 117),(R Z6833 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R Z7706 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z986 4),(R Z5164 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1972 u110 110),(R Z5825 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2935 121),(R Z7191 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4059 u15 15) u90 90),(R (R Z7837 u47 47) u110 110),(R (R Z4059 u15 15) u90 90),(R (R Z4059 u15 15) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4552,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z5339 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2247 48),Z6326,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7458 u47 47),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4965 u15 15) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R (R Z5478 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2611,Z6646,Z2611,Z2611⟩,⟨Z3577,(R (R Z7639 u92 92) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z757,(R (R Z5079 u86 86) u90 90),Z757,Z757⟩,⟨(R Z1813 u100 100),Z5657,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u53 Z2760 53),(R Z6883 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3799,(R (R (R Z7731 u47 47) u64 64) u92 92),Z3799,Z3799⟩⟩,⟨⟨(R u53 Z1036 53),(R (R Z5189 u86 86) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2012,(R (R Z5857 u120 120) u124 124),Z2012,Z2012⟩,⟨(R u57 Z2955 57),Z7236,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4688,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1349,(R Z5384 u90 90),Z1349,Z1349⟩,⟨(R Z2344 u110 110),Z6402,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4998 u15 15) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5503 u91 91) u120 120) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2673,(R (R Z6705 u47 47) u64 64),Z2673,Z2673⟩,⟨Z3625,(R Z7663 u110 110),Z3625,Z3625⟩⟩,⟨⟨Z864,(R (R Z5100 u86 86) u91 91),Z864,Z864⟩,⟨(R u53 Z1879 53),Z5700,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6964,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3841,(R Z7781 u64 64),Z3841,Z3841⟩⟩,⟨⟨Z1093,Z5223,Z1093,Z1093⟩,⟨Z2046,Z5966,Z2046,Z2046⟩,⟨(R u121 Z3037 121),(R (R Z7289 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4352 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1161,(R Z5289 u124 124),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6070,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z3182 u64 64),(R Z7412 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z321,(R (R (R Z4918 u15 15) u86 86) u124 124),Z321,Z321⟩,⟨Z1471,(R (R Z5415 u90 90) u124 124),Z1471,Z1471⟩,⟨(R Z2450 u112 112),(R Z6514 u92 92),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3430,Z7540,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z686 78),(R Z5045 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1680,(R Z5539 u124 124),Z1680,Z1680⟩,⟨(R u53 Z2726 53),Z6798,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3716,(R (R Z7693 u92 92) u110 110),Z3716,Z3716⟩⟩,⟨⟨(R Z964 u91 91),(R Z5140 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,Z5790,Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z7026 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3882,(R Z7820 u47 47),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4496,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1197 32),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,Z6234,Z2221,Z2221⟩,⟨Z3245,(R Z7438 u92 92),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4950 u15 15) u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1501 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6586 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3539,(R Z7604 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z745,(R Z5064 u86 86),Z745,Z745⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R (R Z6838 u64 64) u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3762,(R Z7718 u92 92),Z3762,Z3762⟩⟩,⟨⟨(R u68 Z999 68),(R Z5170 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,(R Z5829 u124 124),Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R Z7198 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4064 u15 15) u91 91),(R (R Z7841 u47 47) u64 64),(R (R Z4064 u15 15) u91 91),(R (R Z4064 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4605 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1254 57),(R Z5357 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z6342,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R Z4971 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1558 32),(R (R Z5485 u91 91) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2635,(R Z6661 u47 47),Z2635,Z2635⟩,⟨Z3591,Z7643,Z3591,Z3591⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5085 u86 86) u90 90) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1822 4),(R Z5677 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z6914 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3808,Z7742,Z3808,Z3808⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5194 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2024,(R Z5861 u124 124),Z2024,Z2024⟩,⟨Z2999,(R Z7246 u92 92),Z2999,Z2999⟩,(R Z4148 u86 86)⟩⟩,⟨⟨⟨Z228,(R (R Z4709 u120 120) u124 124),Z228,Z228⟩,⟨Z1367,(R Z5389 u90 90),Z1367,Z1367⟩,⟨(R u48 Z2350 48),Z6442,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R (R Z7485 u64 64) u110 110),Z3372,Z3372⟩⟩,⟨⟨Z619,(R Z5003 u15 15),Z619,Z619⟩,⟨(R u32 Z1608 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2680,Z6716,Z2680,Z2680⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩,⟨⟨Z885,(R Z5106 u86 86),Z885,Z885⟩,⟨(R u53 Z1888 53),(R Z5705 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),Z6977,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3860,Z7785,Z3860,Z3860⟩⟩,⟨⟨Z1101,Z5229,Z1101,Z1101⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5982,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R Z3075 u64 64),Z7305,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1176,(R (R Z5307 u120 120) u124 124),Z1176,Z1176⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6086 u110 110),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z3206,Z7424,Z3206,Z3206⟩⟩,⟨⟨Z328,(R Z4923 u15 15),Z328,Z328⟩,⟨Z1475,(R Z5420 u91 91),Z1475,Z1475⟩,⟨(R u48 Z2467 48),(R (R Z6531 u64 64) u92 92),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,Z7569,Z3446,Z3446⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5049 u15 15),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u65 Z1700 65),Z5554,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z6820,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,(R Z7697 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R Z969 u91 91),(R Z5146 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1945,(R Z5807 u120 120),Z1945,Z1945⟩,⟨(R u57 Z2927 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3886,(R (R Z7827 u47 47) u110 110),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4520,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5329 u90 90),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2225,Z6294,Z2225,Z2225⟩,⟨Z3258,(R (R Z7443 u64 64) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4955 u15 15) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1507,(R Z5458 u91 91),Z1507,Z1507⟩,⟨Z2571,(R Z6614 u110 110),Z2571,Z2571⟩,⟨Z3550,(R Z7626 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z749,(R (R Z5069 u86 86) u120 120),Z749,Z749⟩,⟨Z1782,Z5580,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z6857,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,(R (R Z7722 u64 64) u92 92),Z3778,Z3778⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5180 u86 86) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),(R Z5834 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2944 121),Z7221,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4088 u15 15),(R (R Z7845 u64 64) u110 110),(R Z4088 u15 15),(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4616,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1309 u10 10),(R Z5362 u90 90),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2316 u47 47),(R Z6358 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3331,Z7468,Z3331,Z3331⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4976 u15 15) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1566,(R (R Z5495 u91 91) u120 120),Z1566,Z1566⟩,⟨Z2661,(R Z6674 u110 110),Z2661,Z2661⟩,⟨Z3596,(R Z7649 u47 47),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5090 u86 86) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1831 4),(R Z5683 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),(R Z6935 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3828,(R Z7756 u47 47),Z3828,Z3828⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5208 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2028,(R Z5866 u124 124),Z2028,Z2028⟩,⟨(R u57 Z3003 57),(R Z7261 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4724 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1400 32),(R Z5396 u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2438,Z6462,Z2438,Z2438⟩,⟨Z3378,Z7504,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z628 78),(R Z5010 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1614 32),Z5524,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2690,Z6749,Z2690,Z2690⟩,⟨Z3647,(R Z7677 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z5111 u86 86) u120 120),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u117 Z1907 117),(R Z5722 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2866,(R Z6981 u64 64),Z2866,Z2866⟩,⟨Z3864,(R Z7790 u64 64),Z3864,Z3864⟩⟩,⟨⟨Z1132,Z5233,Z1132,Z1132⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7349 u92 92) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4405 u120 120),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1180,(R (R Z5313 u90 90) u91 91),Z1180,Z1180⟩,⟨Z2193,Z6174,Z2193,Z2193⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨Z334,(R (R (R Z4937 u15 15) u90 90) u91 91),Z334,Z334⟩,⟨Z1485,(R Z5426 u91 91),Z1485,Z1485⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6546,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3498,(R Z7582 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z736,(R (R Z5054 u15 15) u124 124),Z736,Z736⟩,⟨(R Z1734 u42 42),Z5560,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),(R Z6825 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R (R Z7701 u92 92) u110 110),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z978 4),(R Z5160 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,(R Z5813 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2931 121),(R Z7036 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R Z4051 u15 15) u86 86),(R Z7832 u64 64),(R (R Z4051 u15 15) u86 86),(R (R Z4051 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4539 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5335 u90 90),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2239,(R Z6306 u92 92),Z2239,Z2239⟩,⟨Z3263,Z7453,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4961 u15 15) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1515 32),(R Z5462 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2585,Z6630,Z2585,Z2585⟩,⟨Z3568,(R Z7634 u92 92),Z3568,Z3568⟩⟩,⟨⟨Z753,(R (R (R Z5073 u86 86) u90 90) u91 91),Z753,Z753⟩,⟨Z1802,(R Z5584 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2755 53),(R (R Z6878 u47 47) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3787,(R (R Z7726 u64 64) u92 92),Z3787,Z3787⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5184 u86 86) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2007,(R Z5853 u120 120),Z2007,Z2007⟩,⟨(R u57 Z2948 57),Z7229,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4108 u15 15) u120 120),(R (R Z7849 u47 47) u110 110),(R (R Z4108 u15 15) u120 120),(R (R Z4108 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4644,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1314 u10 10),(R (R Z5369 u90 90) u120 120),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2321 u47 47),Z6378,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3339,(R Z7476 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z551 4),(R Z4993 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1594,(R (R Z5499 u91 91) u120 120),Z1594,Z1594⟩,⟨Z2667,(R (R Z6690 u47 47) u110 110),Z2667,Z2667⟩,⟨Z3616,(R Z7657 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5096 u86 86) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),(R Z5695 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z6942 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3832,(R (R Z7763 u47 47) u110 110),Z3832,Z3832⟩⟩,⟨⟨Z1082,(R Z5216 u91 91),Z1082,Z1082⟩,⟨(R u48 Z2032 48),(R Z5871 u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3013 57),(R Z7280 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z4907 u15 15) u86 86),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1410,(R Z5406 u90 90),Z1410,Z1410⟩,⟨Z2442,(R Z6482 u47 47),Z2442,Z2442⟩,⟨Z3385,(R Z7512 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z635 78),(R Z5030 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1623 32),(R Z5529 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6781,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3674,(R (R Z7682 u47 47) u110 110),Z3674,Z3674⟩⟩,⟨⟨Z917,(R Z5127 u86 86),Z917,Z917⟩,⟨(R u117 Z1914 117),Z5741,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2882,(R (R Z6991 u64 64) u92 92),Z2882,Z2882⟩,⟨Z3874,(R Z7799 u110 110),Z3874,Z3874⟩⟩,⟨⟨Z1146,(R Z5254 u120 120),Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R Z6018 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7386,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z4300 u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4328 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1157,(R Z5281 u120 120),Z1157,Z1157⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3179 u64 64),Z7402,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4915 u15 15) u86 86),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1450,(R (R (R Z5412 u90 90) u120 120) u124 124),Z1450,Z1450⟩,⟨Z2447,(R Z6509 u92 92),Z2447,Z2447⟩,⟨Z3425,(R (R Z7521 u64 64) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z681 78),(R Z5042 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5536,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2723 53),Z6791,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3683,(R Z7687 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z942,(R (R Z5135 u86 86) u124 124),Z942,Z942⟩,⟨Z1931,(R Z5749 u120 120),Z1931,Z1931⟩,⟨(R u57 Z2916 57),Z7022,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3879,(R (R Z7814 u64 64) u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4472,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z5321 u90 90) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2216,(R Z6218 u110 110),Z2216,Z2216⟩,⟨(R Z3237 u47 47),(R Z7434 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4946 u15 15) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1498,(R Z5443 u91 91),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3531,Z7599,Z3531,Z3531⟩⟩,⟨⟨Z741,(R Z5059 u86 86),Z741,Z741⟩,⟨(R u106 Z1746 106),Z5572,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2742 117),(R (R Z6835 u92 92) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,(R Z7710 u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z987 4),(R Z5166 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),Z5826,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),Z7193,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4060 u15 15) u90 90),(R Z7838 u110 110),(R (R Z4060 u15 15) u90 90),(R (R Z4060 u15 15) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4592,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1244 57),(R Z5352 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2248 48),Z6330,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7459,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4967 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1554 32),(R Z5479 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2613,Z6653,Z2613,Z2613⟩,⟨Z3579,(R (R Z7640 u47 47) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z5080 u86 86) u90 90),Z758,Z758⟩,⟨(R Z1814 u100 100),(R Z5660 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2761 53),Z6902,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3801,(R (R Z7732 u64 64) u92 92),Z3801,Z3801⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5191 u86 86) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,(R Z5858 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2977 121),(R Z7237 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4125 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4696 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,(R (R Z5386 u90 90) u120 120),Z1358,Z1358⟩,⟨(R Z2345 u110 110),Z6418,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3355,(R Z7482 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4999 u15 15) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5504 u91 91) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2677,(R (R Z6706 u47 47) u64 64),Z2677,Z2677⟩,⟨Z3633,Z7665,Z3633,Z3633⟩⟩,⟨⟨Z869,(R (R Z5101 u86 86) u91 91),Z869,Z869⟩,⟨(R u53 Z1883 53),(R (R Z5702 u120 120) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2822 53),(R Z6970 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3854,Z7782,Z3854,Z3854⟩⟩,⟨⟨Z1097,Z5224,Z1097,Z1097⟩,⟨(R u48 Z2050 48),Z5970,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3039 121),(R (R Z7291 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4356 u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R Z5299 u120 120),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6074,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3183,Z7414,Z3183,Z3183⟩⟩,⟨⟨Z322,(R (R Z4919 u15 15) u86 86),Z322,Z322⟩,⟨Z1472,(R (R Z5416 u90 90) u124 124),Z1472,Z1472⟩,⟨(R Z2451 u112 112),(R (R Z6518 u92 92) u110 110),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3441,(R Z7556 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5046 u15 15),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2727 53),Z6800,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3718,(R (R Z7694 u47 47) u92 92),Z3718,Z3718⟩⟩,⟨⟨Z966,(R Z5142 u86 86),Z966,Z966⟩,⟨Z1939,(R Z5792 u120 120),Z1939,Z1939⟩,⟨(R u57 Z2921 57),(R Z7027 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3883,(R Z7822 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4500 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1200 32),(R (R Z5325 u90 90) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨Z3246,(R Z7439 u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4951 u15 15) u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1502 32),(R (R Z5451 u91 91) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6594,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R Z7617 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z746,(R Z5065 u86 86),Z746,Z746⟩,⟨Z1770,(R Z5577 u120 120),Z1770,Z1770⟩,⟨(R u117 Z2747 117),Z6842,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,(R (R Z7719 u92 92) u110 110),Z3763,Z3763⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5171 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,Z5830,Z1981,Z1981⟩,⟨(R u121 Z2941 121),(R Z7199 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4068 u15 15),(R Z7842 u64 64),(R Z4068 u15 15),(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4607 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),(R (R Z5359 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6346 u64 64),Z2295,Z2295⟩,⟨Z3323,(R Z7464 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4973 u15 15),Z493,Z493⟩,⟨(R u32 Z1560 32),(R Z5486 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2639,(R Z6662 u47 47),Z2639,Z2639⟩,⟨Z3593,Z7644,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5086 u86 86) u90 90),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u4 Z1825 4),Z5678,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3823,(R Z7747 u64 64),Z3823,Z3823⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5200 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2025,(R (R Z5863 u120 120) u124 124),Z2025,Z2025⟩,⟨(R u57 Z3000 57),(R (R Z7247 u64 64) u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4157 u86 86)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4712 u120 120) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5391 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2351 48),(R Z6449 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3373,(R Z7486 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5004 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),(R Z5508 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2683,Z6719,Z2683,Z2683⟩,⟨Z3642,(R Z7674 u110 110),Z3642,Z3642⟩⟩,⟨⟨Z887,(R Z5107 u86 86),Z887,Z887⟩,⟨(R u117 Z1900 117),(R Z5706 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R Z6978 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3861,(R Z7786 u64 64),Z3861,Z3861⟩⟩,⟨⟨Z1102,Z5230,Z1102,Z1102⟩,⟨(R (R Z2078 u100 100) u112 112),Z5990,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R Z3077 u64 64),Z7335,(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R Z5308 u120 120),Z1177,Z1177⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6090 u47 47),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3207 u110 110),Z7425,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z329,(R Z4925 u15 15),Z329,Z329⟩,⟨Z1476,(R Z5422 u91 91),Z1476,Z1476⟩,⟨(R u48 Z2469 48),(R (R Z6532 u64 64) u92 92),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,Z7576,Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5051 u15 15) u120 120) u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1706,(R Z5555 u120 120),Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6821,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R Z7698 u92 92),Z3729,Z3729⟩⟩,⟨⟨Z970,(R Z5147 u86 86),Z970,Z970⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R u57 Z2928 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3898 u15 15),(R Z7828 u110 110),(R Z3898 u15 15),(R Z3898 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4524,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5331 u90 90),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2236,Z6298,Z2236,Z2236⟩,⟨Z3259,Z7444,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4957 u15 15) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,(R Z5459 u91 91),Z1509,Z1509⟩,⟨Z2576,(R Z6618 u47 47),Z2576,Z2576⟩,⟨Z3563,(R (R Z7631 u47 47) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z750,(R (R Z5070 u86 86) u124 124),Z750,Z750⟩,⟨Z1787,(R (R Z5581 u120 120) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z6862 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,(R (R Z7723 u92 92) u110 110),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5181 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R Z5835 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7223 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4092 u15 15),(R Z7846 u47 47),(R Z4092 u15 15),(R Z4092 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4632,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1310,(R Z5364 u90 90),Z1310,Z1310⟩,⟨(R Z2318 u47 47),Z6362,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3333,Z7472,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z4977 u15 15),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1568,(R (R Z5496 u91 91) u124 124),Z1568,Z1568⟩,⟨Z2663,(R Z6677 u47 47),Z2663,Z2663⟩,⟨Z3613,Z7650,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5091 u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5684 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),Z6938,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3829,Z7757,Z3829,Z3829⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5210 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2029,(R Z5867 u124 124),Z2029,Z2029⟩,⟨(R u57 Z3010 57),(R Z7264 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u78 Z256 78),(R (R Z4904 u15 15) u86 86),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1401 32),(R Z5403 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2439,Z6470,Z2439,Z2439⟩,⟨Z3380,Z7505,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z629 78),(R Z5011 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1617 32),Z5526,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2696,Z6752,Z2696,Z2696⟩,⟨Z3651,(R Z7678 u110 110),Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5112 u86 86) u124 124),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 Z1909 117),(R Z5728 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,(R Z6986 u92 92),Z2878,Z2878⟩,⟨Z3866,(R (R Z7791 u47 47) u110 110),Z3866,Z3866⟩⟩,⟨⟨Z1134,Z5234,Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7352 u64 64) u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4407 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1181,(R (R Z5315 u90 90) u91 91),Z1181,Z1181⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7430 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4938 u15 15) u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1487,(R (R Z5427 u91 91) u120 120),Z1487,Z1487⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6554 u110 110),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3505,(R (R Z7584 u92 92) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z737,(R (R Z5055 u15 15) u124 124),Z737,Z737⟩,⟨(R Z1736 u42 42),Z5561,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R (R Z7702 u47 47) u92 92),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5161 u86 86) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,(R Z5814 u124 124),Z1963,Z1963⟩,⟨(R u121 Z2932 121),Z7188,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4052 u15 15) u86 86),(R Z7834 u47 47),(R (R Z4052 u15 15) u86 86),(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4540 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5336 u90 90) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2240,Z6310,Z2240,Z2240⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7455,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1518,(R Z5475 u91 91),Z1518,Z1518⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3570,(R Z7635 u92 92),Z3570,Z3570⟩⟩,⟨⟨Z754,(R (R Z5074 u86 86) u90 90),Z754,Z754⟩,⟨Z1803,(R Z5585 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2756 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3789,(R (R (R Z7727 u47 47) u92 92) u110 110),Z3789,Z3789⟩⟩,⟨⟨(R u53 Z1030 53),(R Z5186 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2008,(R Z5854 u124 124),Z2008,Z2008⟩,⟨(R u57 Z2950 57),Z7230,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R Z4112 u15 15) u124 124),(R (R (R Z7850 u47 47) u64 64) u110 110),(R (R Z4112 u15 15) u124 124),(R (R Z4112 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4676,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1344,(R (R Z5370 u90 90) u124 124),Z1344,Z1344⟩,⟨Z2334,(R Z6386 u110 110),Z2334,Z2334⟩,⟨Z3341,Z7477,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z554 4),(R Z4994 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1595,(R (R Z5500 u91 91) u124 124),Z1595,Z1595⟩,⟨Z2668,(R Z6694 u110 110),Z2668,Z2668⟩,⟨Z3617,Z7658,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5097 u86 86) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),Z5697,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),Z6944,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,(R (R Z7765 u64 64) u110 110),Z3833,Z3833⟩⟩,⟨⟨Z1087,(R (R Z5218 u91 91) u120 120),Z1087,Z1087⟩,⟨Z2033,(R Z5872 u124 124),Z2033,Z2033⟩,⟨(R u57 Z3014 57),Z7281,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨Z281,(R (R Z4909 u15 15) u86 86),Z281,Z281⟩,⟨(R u32 Z1412 32),(R Z5407 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2443,Z6486,Z2443,Z2443⟩,⟨Z3386,(R Z7513 u92 92),Z3386,Z3386⟩⟩,⟨⟨Z639,(R (R Z5032 u15 15) u120 120),Z639,Z639⟩,⟨(R (R u32 Z1628 32) u64 64),Z5530,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z6782 u92 92),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3675,(R Z7683 u110 110),Z3675,Z3675⟩⟩,⟨⟨Z932,(R Z5129 u86 86),Z932,Z932⟩,⟨(R u117 Z1917 117),(R Z5743 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R Z7000 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3875,Z7801,Z3875,Z3875⟩⟩,⟨⟨Z1151,Z5259,Z1151,Z1151⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6022,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4304 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4336 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,Z5286,Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3180 u64 64),Z7405,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z315,(R (R Z4916 u15 15) u86 86),Z315,Z315⟩,⟨Z1469,(R (R Z5413 u90 90) u120 120),Z1469,Z1469⟩,⟨(R Z2448 u112 112),(R Z6510 u92 92),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5043 u15 15) u120 120),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1659,Z5537,Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z6792 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3684,(R Z7688 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z950,(R Z5136 u86 86),Z950,Z950⟩,⟨Z1933,(R Z5751 u124 124),Z1933,Z1933⟩,⟨(R u57 Z2917 57),(R Z7023 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3880,(R (R Z7816 u47 47) u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4484,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1193 32),(R (R Z5322 u90 90) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2219,(R Z6222 u47 47),Z2219,Z2219⟩,⟨Z3243,(R Z7435 u92 92),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4948 u15 15) u90 90) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1499,(R Z5445 u91 91),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3536,(R Z7601 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z743,(R Z5061 u86 86),Z743,Z743⟩,⟨(R u106 Z1755 106),(R Z5573 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2743 117),(R (R Z6836 u47 47) u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3759,(R (R Z7715 u47 47) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5168 u86 86) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),Z5827,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),Z7194,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4061 u15 15) u91 91),(R (R Z7839 u64 64) u110 110),(R (R Z4061 u15 15) u91 91),(R (R Z4061 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z174 u66 66) 68) u76 76) u100 100),Z4600,(R (R (R u68 (R Z174 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z174 u66 66) 68) u76 76) u100 100)⟩,⟨(R u57 Z1248 57),(R Z5354 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2259 48),(R Z6334 u110 110),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7460 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4968 u15 15),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1555 32),(R Z5482 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,⟨Z3586,(R Z7641 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5082 u86 86) u90 90),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1815 u100 100),Z5674,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2762 53),Z6904,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3803,Z7735,Z3803,Z3803⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5192 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2018,(R Z5859 u120 120),Z2018,Z2018⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7242 u92 92),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R (R Z4128 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4700 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1363,(R (R Z5387 u90 90) u124 124),Z1363,Z1363⟩,⟨(R Z2346 u110 110),Z6426,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3357,(R (R Z7483 u47 47) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z5000 u15 15),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5505 u91 91) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2678,(R (R Z6708 u47 47) u64 64),Z2678,Z2678⟩,⟨Z3635,(R Z7666 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z879,(R Z5103 u86 86),Z879,Z879⟩,⟨(R u53 Z1885 53),(R Z5703 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R Z6971 u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3858,(R Z7783 u110 110),Z3858,Z3858⟩⟩,⟨⟨Z1098,Z5226,Z1098,Z1098⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨(R Z3073 u64 64),(R Z7292 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4360 u91 91) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,(R Z5300 u124 124),Z1164,Z1164⟩,⟨(R u106 Z2176 106),Z6078,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3199,Z7421,Z3199,Z3199⟩⟩,⟨⟨Z323,(R (R Z4920 u15 15) u86 86),Z323,Z323⟩,⟨Z1473,(R Z5417 u90 90),Z1473,Z1473⟩,⟨(R Z2452 u112 112),(R Z6526 u92 92),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3443,(R (R Z7563 u64 64) u110 110),Z3443,Z3443⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5047 u15 15) u120 120),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u65 Z1692 65),Z5551,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),(R Z6818 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R Z7695 u92 92),Z3719,Z3719⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5144 u86 86) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1942,(R Z5803 u120 120),Z1942,Z1942⟩,⟨(R u57 Z2922 57),(R Z7028 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3884,(R Z7824 u47 47),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4504 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1202 32),(R (R Z5326 u90 90) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨Z3247,(R (R Z7440 u92 92) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4952 u15 15) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1504 32),(R Z5452 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6602,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,(R Z7620 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z747,(R Z5067 u86 86),Z747,Z747⟩,⟨Z1776,(R Z5578 u124 124),Z1776,Z1776⟩,⟨(R u117 Z2748 117),(R Z6847 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3775,(R (R Z7720 u47 47) u92 92),Z3775,Z3775⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5178 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R (R Z5832 u120 120) u124 124),Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z7200,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4076 u15 15),(R (R Z7843 u47 47) u110 110),(R Z4076 u15 15),(R Z4076 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4608 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R Z5360 u90 90) u124 124),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2302,(R Z6348 u64 64),Z2302,Z2302⟩,⟨Z3325,Z7466,Z3325,Z3325⟩⟩,⟨⟨(R Z514 u15 15),(R Z4974 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1562 32),(R Z5487 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,Z6666,Z2649,Z2649⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z5087 u86 86) u90 90),Z811,Z811⟩,⟨(R u4 Z1827 4),Z5679,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3826,(R Z7753 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5204 u90 90) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2026,(R Z5864 u120 120),Z2026,Z2026⟩,⟨(R u57 Z3001 57),(R Z7256 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4159 u86 86)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4716 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1398,(R (R Z5393 u90 90) u120 120),Z1398,Z1398⟩,⟨Z2356,(R Z6450 u92 92),Z2356,Z2356⟩,⟨Z3375,(R (R Z7487 u47 47) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5008 u15 15) u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),Z5521,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2684,Z6725,Z2684,Z2684⟩,⟨Z3644,(R Z7675 u47 47),Z3644,Z3644⟩⟩,⟨⟨Z888,(R Z5109 u86 86),Z888,Z888⟩,⟨(R u117 Z1903 117),Z5707,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z6979 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3862,(R Z7787 u110 110),Z3862,Z3862⟩⟩,⟨⟨Z1129,(R Z5231 u120 120),Z1129,Z1129⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5994,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R Z3078 u64 64),(R Z7342 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4401,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,(R Z5309 u120 120),Z1178,Z1178⟩,⟨(R (R u106 Z2183 106) u110 110),Z6094,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3208 u110 110),Z7426,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z330,(R Z4926 u15 15),Z330,Z330⟩,⟨Z1478,(R Z5423 u91 91),Z1478,Z1478⟩,⟨(R u48 Z2472 48),Z6538,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3491,(R Z7577 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z733,(R (R Z5052 u15 15) u120 120),Z733,Z733⟩,⟨Z1712,(R Z5556 u124 124),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R Z7699 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z973 4),(R Z5157 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1948,(R (R Z5811 u120 120) u124 124),Z1948,Z1948⟩,⟨(R u57 Z2929 57),(R Z7034 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3954,(R (R Z7829 u64 64) u110 110),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4536,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5332 u90 90),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2237,Z6302,Z2237,Z2237⟩,⟨Z3260,Z7447,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4958 u15 15) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1511 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,Z6622,Z2581,Z2581⟩,⟨Z3564,(R Z7632 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z751,(R Z5071 u86 86),Z751,Z751⟩,⟨Z1788,(R Z5582 u120 120),Z1788,Z1788⟩,⟨Z2753,(R Z6868 u64 64),Z2753,Z2753⟩,⟨Z3784,(R (R Z7724 u47 47) u92 92),Z3784,Z3784⟩⟩,⟨⟨(R Z1018 u92 92),(R Z5182 u86 86),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2003 u47 47),(R Z5836 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2946,(R Z7226 u64 64),Z2946,Z2946⟩,⟨(R Z4100 u15 15),(R (R Z7847 u47 47) u64 64),(R Z4100 u15 15),(R Z4100 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4636 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1311 u10 10),(R Z5365 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2319 u47 47),Z6370,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3335,(R Z7473 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z4978 u15 15),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1571,(R Z5497 u91 91),Z1571,Z1571⟩,⟨Z2665,(R Z6678 u47 47),Z2665,Z2665⟩,⟨Z3614,(R Z7651 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5093 u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z5693,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z6940,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3830,(R Z7758 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5211 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,(R (R Z5869 u120 120) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R Z7275 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4176 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1406 32),(R (R Z5404 u90 90) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2440,Z6474,Z2440,Z2440⟩,⟨Z3382,Z7510,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5025 u15 15) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1618 32),Z5527,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6767,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨Z3671,(R Z7679 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z5113 u86 86),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u117 Z1911 117),(R Z5729 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2880 u64 64),(R (R Z6988 u92 92) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3868,(R (R Z7795 u47 47) u64 64),Z3868,Z3868⟩⟩,⟨⟨Z1135,Z5247,Z1135,Z1135⟩,⟨(R u57 Z2097 57),Z6010,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4408 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R (R Z5316 u90 90) u91 91),Z1182,Z1182⟩,⟨(R Z2210 u47 47),Z6206,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7431 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4940 u15 15) u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1495,(R (R Z5428 u91 91) u124 124),Z1495,Z1495⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6558 u47 47),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3527,(R Z7586 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z738,(R Z5056 u15 15),Z738,Z738⟩,⟨(R Z1738 u42 42),(R Z5562 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R Z7703 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5162 u86 86) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,(R Z5815 u124 124),Z1966,Z1966⟩,⟨(R u121 Z2933 121),Z7189,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4056 u15 15),Z7835,(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4544 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R (R Z5337 u90 90) u124 124),Z1235,Z1235⟩,⟨Z2241,Z6318,Z2241,Z2241⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7456,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u78 Z1536 78),(R Z5476 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2608,(R Z6638 u110 110),Z2608,Z2608⟩,⟨Z3574,(R Z7637 u92 92),Z3574,Z3574⟩⟩,⟨⟨Z755,(R (R Z5076 u86 86) u90 90),Z755,Z755⟩,⟨Z1805,Z5654,Z1805,Z1805⟩,⟨(R u53 Z2757 53),(R Z6881 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3792,(R (R (R Z7729 u64 64) u92 92) u110 110),Z3792,Z3792⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u57 Z2951 57),Z7232,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4116 u15 15),(R (R Z7851 u64 64) u110 110),(R Z4116 u15 15),(R Z4116 u15 15)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4680 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1346,(R Z5371 u90 90),Z1346,Z1346⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,⟨Z3351,(R Z7478 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z555 4),(R Z4996 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1599,(R Z5501 u91 91),Z1599,Z1599⟩,⟨Z2671,(R (R Z6697 u64 64) u110 110),Z2671,Z2671⟩,⟨Z3619,(R Z7659 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5698 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R Z6945 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,(R (R Z7767 u47 47) u64 64),Z3835,Z3835⟩⟩,⟨⟨Z1088,(R (R Z5219 u91 91) u124 124),Z1088,Z1088⟩,⟨(R u48 Z2038 48),Z5954,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3015 57),(R Z7282 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4200⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z4910 u15 15) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1413 32),(R (R Z5408 u90 90) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2444,Z6487,Z2444,Z2444⟩,⟨Z3390,(R Z7516 u92 92),Z3390,Z3390⟩⟩,⟨⟨Z641,(R (R Z5033 u15 15) u124 124),Z641,Z641⟩,⟨(R (R u32 Z1629 32) u64 64),Z5531,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z6785,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3677,(R (R Z7684 u64 64) u110 110),Z3677,Z3677⟩⟩,⟨⟨Z935,(R Z5130 u86 86),Z935,Z935⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R Z2884 u64 64),(R Z7012 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3876,(R Z7804 u110 110),Z3876,Z3876⟩⟩,⟨⟨Z1152,Z5263,Z1152,Z1152⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6034,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7394 u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4308 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28051 ok28051)
